import Netconf.Time

/-! Frame properties for arbitrary interleavings of other sessions. -/
namespace Netconf

def value (s : State) : Store → Config
  | .running => s.db.running
  | .candidate => s.db.candidate

/-- Foreign RPCs, connection setup, and other sessions' disconnects.
    Excludes a forced termination of the holder. Clock and reboot events
    are treated separately because neither is another client's RPC. -/
def Foreign (i : Sid) : Input → Prop
  | .rpc j op _ => i ≠ j ∧ op ≠ .kill i
  | .lost j => i ≠ j
  | .hello _ => True
  | _ => False

def Protected (s t : State) (i : Sid) (d : Store) : Prop :=
  i ∈ t.core.holders d ∧ value t d = value s d

variable {π : Policy} {s t : State} {i j : Sid} {d : Store} {a : Input}
  {op : Rpc} {f : Fault} {r : Reply} {p : Pending}

theorem frozen_candidate (held : i ∈ s.core.candLocks) (v : Config) :
    (setRunning s v).db.candidate = s.db.candidate := by
  have busy : s.core.candLocks ≠ [] := by intro h; simp [h] at held
  simp [setRunning,writeRunning,busy]

theorem exit_protection (v : Valid s) (held : i ∈ s.core.holders d) (ne : i ≠ j) :
    Protected s (terminate s j) i d := by
  refine ⟨(termination_locks s j i d).1.mpr ⟨held,ne⟩,?_⟩
  cases d with
  | running =>
    change (terminate s j).db.running = s.db.running
    rw [termination_running]
    unfold onExit
    split
    · rfl
    · rename_i q hq
      have eq := (v.ticket q hq).compatible i held
      have no : q.origin ≠ j := eq.symm ▸ ne
      simp [no]
  | candidate =>
    have hj : j ∉ s.core.candLocks := fun h => ne (Core.exclusive v.core held h)
    change (terminate s j).db.candidate = s.db.candidate
    simp only [terminate,if_neg hj]
    unfold onExit
    split
    · rfl
    · split
      · exact frozen_candidate held _
      · rfl

theorem rpc_protection (v : Valid s) (held : i ∈ s.core.holders d) (ne : i ≠ j)
    (safe : op ≠ .kill i) (h : Step π s (.rpc j op f) .ok t) : Protected s t i d := by
  have hd := (rpc_ok h).2.2
  have blockedHere := blocked held ne
  cases op with
  | lock target =>
    obtain ⟨free,_,rfl⟩ := acquired hd
    cases d <;> cases target <;> simp [Core.holders] at free held <;>
      simp_all [Protected,Core.holders,Core.grant,value]
  | unlock target =>
    obtain ⟨hj,rfl⟩ := released hd
    by_cases same : target = d
    · subst target
      exact False.elim (ne (Core.exclusive v.core held hj))
    · cases d <;> cases target <;>
        simp_all [Protected,Core.holders,Core.release,value,sync]
  | edit target patch =>
    obtain ⟨can,_,rfl⟩ := edited hd
    by_cases same : target = d
    · subst target
      simp [blockedHere] at can
    · cases d <;> cases target <;> try contradiction
      · exact ⟨held,rfl⟩
      · exact ⟨held,frozen_candidate held _⟩
  | commit =>
    obtain ⟨runLock,candLock,_⟩ := committed hd
    cases d <;> simp [Core.holders,runLock,candLock] at blockedHere
  | discard =>
    obtain ⟨can,_,rfl⟩ := discarded hd
    cases d
    · exact ⟨held,rfl⟩
    · simp [Core.holders,can] at blockedHere
  | cancel =>
    obtain ⟨q,_,_,can,rfl⟩ := canceled hd
    cases d
    · simp [Core.holders,can] at blockedHere
    · exact ⟨held,frozen_candidate held _⟩
  | close =>
    rw [close_terminates h]
    exact exit_protection v held ne
  | kill k =>
    rw [(kill_terminates h).2.2.2]
    exact exit_protection v held (fun eq => safe (congrArg Rpc.kill eq.symm))

theorem foreign_step (v : Valid s) (held : i ∈ s.core.holders d)
    (other : Foreign i a) (h : Step π s a r t) : Protected s t i d := by
  cases a with
  | rpc j op f =>
    by_cases eq : r = .ok
    · subst r
      exact rpc_protection v held other.1 other.2 h
    · rw [rpc_non_success h eq]
      exact ⟨held,rfl⟩
  | lost j =>
    simp [Step,step] at h
    rw [← h.1]
    exact exit_protection v held other
  | hello b =>
    cases b <;> simp [Step,step] at h <;> rw [← h.1] <;>
      cases d <;> exact ⟨held,rfl⟩
  | _ => exact False.elim other

/-- No bound on the number of RPCs or sessions. One lock suffices for one store. -/
theorem isolation (h : Reach π s) (held : i ∈ s.core.holders d)
    (as : List Input) (others : ∀ a ∈ as, Foreign i a) :
    Protected s (run π s as) i d := by
  induction as generalizing s with
  | nil => exact ⟨held,rfl⟩
  | cons a as ih =>
    have st : Step π s a (step π s a).2 (step π s a).1 := rfl
    obtain ⟨kept,eq⟩ := foreign_step (reachable_valid h) held (others a (by simp)) st
    obtain ⟨lock,frame⟩ := ih (Reach.next h st) kept (fun b hb => others b (List.mem_cons_of_mem _ hb))
    exact ⟨lock,frame.trans eq⟩

theorem both_stores (h : Reach π s) (hr : i ∈ s.core.runLocks)
    (hc : i ∈ s.core.candLocks) (as : List Input) (others : ∀ a ∈ as, Foreign i a) :
    (run π s as).db.running = s.db.running ∧
    (run π s as).db.candidate = s.db.candidate :=
  ⟨(isolation (d := .running) h hr as others).2,
   (isolation (d := .candidate) h hc as others).2⟩

/-- The lock remains, but the holder's own scheduled rollback is allowed
    to change running on expiry. This also handles early ticks. -/
theorem clock_lock (h : Reach π s) (held : i ∈ s.core.runLocks)
    (n : Nat) (changed : (elapse s n).db.running ≠ s.db.running) :
    ∃ q, s.pending = some q ∧ q.origin = i ∧ q.left ≤ n ∧
      (elapse s n).db.running = q.saved := by
  cases hp : s.pending with
  | none => simp [elapse,hp] at changed
  | some q =>
    by_cases due : q.left ≤ n
    · exact ⟨q,rfl,(pending_invariant h hp).compatible i held,due,(timeout_rollback hp due).1⟩
    · rw [before_timeout hp (Nat.lt_of_not_ge due)] at changed
      exact False.elim (changed rfl)

theorem clock_candidate (held : i ∈ s.core.candLocks) (n : Nat) :
    (elapse s n).db.candidate = s.db.candidate := by
  unfold elapse
  split
  · rfl
  · split
    · exact frozen_candidate held _
    · rfl

end Netconf
