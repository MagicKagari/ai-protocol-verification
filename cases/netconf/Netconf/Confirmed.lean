import Netconf.Invariants

namespace Netconf

variable {π : Policy} {s t : State} {i j : Sid} {d : Store} {n : Nat}
  {p q : Pending} {f : Fault} {m : Mode} {key newKey : Option Token}
  {duration : Option Nat} {tok : Token}

@[simp] theorem write_running (db : DB) (xs : List Sid) (v : Config) :
    (writeRunning db xs v).running = v := by unfold writeRunning; split <;> rfl

@[simp] theorem restore_running : (restore s p).db.running = p.saved :=
  write_running _ _ _

theorem opens_window (hp : s.pending = none)
    (h : Step π s (.rpc i (.commit (.confirmed duration newKey) key) f) .ok t) :
    key = none ∧ t.pending = some ⟨i,newKey,s.db.running,duration.getD defaultTime⟩ ∧
    t.db.running = s.db.candidate := by
  obtain ⟨_,_,auth,_,next,planOk,rfl⟩ := committed (rpc_ok h).2.2
  simp [accepts,hp] at auth
  simp only [plan,hp] at planOk
  split at planOk
  · contradiction
  · cases planOk
    exact ⟨auth,rfl,rfl⟩

theorem extends_window (hp : s.pending = some p)
    (h : Step π s (.rpc i (.commit (.confirmed duration newKey) key) f) .ok t) :
    newKey = none ∧ t.pending = some { p with left := duration.getD defaultTime } ∧
    t.db.running = s.db.candidate := by
  obtain ⟨_,_,_,_,next,planOk,rfl⟩ := committed (rpc_ok h).2.2
  simp only [plan,hp] at planOk
  split at planOk
  · contradiction
  · split at planOk
    · cases planOk
      exact ⟨by assumption,rfl,rfl⟩
    · contradiction

theorem confirms (h : Step π s (.rpc i (.commit .plain key) f) .ok t) :
    t.pending = none ∧ t.db = sync s.db.candidate := by
  obtain ⟨_,_,_,_,next,hp,rfl⟩ := committed (m := .plain) (rpc_ok h).2.2
  simp [plan] at hp
  exact ⟨hp.symm,rfl⟩

/-- No key bypass, including for the origin. -/
theorem commit_authorized (hp : s.pending = some p)
    (h : Step π s (.rpc i (.commit m key) f) .ok t) :
    (p.token = none → i = p.origin ∧ key = none) ∧
    (∀ k, p.token = some k → key = some k) := by
  have ok := (committed (rpc_ok h).2.2).2.2.1
  cases he : p.token <;> simp [accepts,hp,matchesKey,he] at ok ⊢
  · exact ⟨ok.1.symm,ok.2⟩
  · exact ok

theorem cancel_authorized (hp : s.pending = some p)
    (h : Step π s (.rpc i (.cancel key) f) .ok t) :
    (p.token = none → i = p.origin ∧ key = none) ∧
    (∀ k, p.token = some k → key = some k) := by
  obtain ⟨q,hq,ok,_,_⟩ := canceled (rpc_ok h).2.2
  have := Option.some.inj (hq.symm.trans hp)
  subst q
  cases he : p.token <;> simp [matchesKey,he] at ok ⊢
  · exact ⟨ok.1.symm,ok.2⟩
  · exact ok

theorem cancel_wrong_key (live : i ∈ s.core.live) (permit : π i ≠ .reader)
    (access : contentOK s (π i) (.cancel key) = true)
    (hp : s.pending = some p) (hk : p.token = some tok) (wrong : key ≠ some tok) :
    Step π s (.rpc i (.cancel key) f) (.error .invalidValue) s := by
  simp [Step,step,live,allowed,permit,access,dispatch,cancel,hp,matchesKey,hk,wrong,respond]

theorem cancel_rollback (hp : s.pending = some p)
    (h : Step π s (.rpc i (.cancel key) f) .ok t) :
    t.db.running = p.saved ∧ t.pending = none := by
  obtain ⟨q,hq,_,_,rfl⟩ := canceled (rpc_ok h).2.2
  have := Option.some.inj (hq.symm.trans hp)
  subst q
  exact ⟨restore_running,rfl⟩

theorem timeout_rollback (hp : s.pending = some p) (due : p.left ≤ n) :
    (elapse s n).db.running = p.saved ∧ (elapse s n).pending = none := by
  simp only [elapse,hp,if_pos due]
  exact ⟨restore_running,rfl⟩

theorem before_timeout (hp : s.pending = some p) (early : n < p.left) :
    elapse s n = { s with pending := some { p with left := p.left - n } } := by
  simp [elapse,hp,Nat.not_le.mpr early]

theorem idle_clock (hp : s.pending = none) (n : Nat) : elapse s n = s := by
  simp [elapse,hp]

/-- Exact per-field criterion for a rollback to preserve the last visible value.
    The observer can be a projection, or even the identity on the whole DB image. -/
theorem rollback_preserves_iff {α : Type} (observe : Config → α)
    (hp : s.pending = some p) (due : p.left ≤ n) :
    observe (elapse s n).db.running = observe s.db.running ↔
      observe p.saved = observe s.db.running := by
  rw [(timeout_rollback hp due).1]

theorem close_terminates (h : Step π s (.rpc i .close f) .ok t) :
    t = terminate s i := (Except.ok.inj (rpc_ok h).2.2).symm

theorem kill_terminates (h : Step π s (.rpc i (.kill j) f) .ok t) :
    π i = .admin ∧ i ≠ j ∧ j ∈ s.core.live ∧ t = terminate s j := by
  obtain ⟨_,a,b⟩ := rpc_ok h
  simp [allowed] at a
  simp only [dispatch] at b
  split at b
  · rename_i cond
    exact ⟨a,cond.1,cond.2,(Except.ok.inj b).symm⟩
  · contradiction

theorem termination_locks (s : State) (i j : Sid) (d : Store) :
    (j ∈ (terminate s i).core.holders d ↔ j ∈ s.core.holders d ∧ j ≠ i) ∧
    (j ∈ (terminate s i).core.live ↔ j ∈ s.core.live ∧ j ≠ i) :=
  ⟨Core.disconnect_holds,Core.disconnect_live⟩

theorem termination_discards (hc : i ∈ s.core.candLocks) :
    (terminate s i).db = sync (terminate s i).db.running := by
  simp [terminate,hc,sync]

@[simp] theorem termination_running :
    (terminate s i).db.running = (onExit s i).db.running := by
  simp only [terminate]
  split <;> rfl

theorem exit_rollback (hp : s.pending = some p) (localKey : p.token = none) :
    (terminate s p.origin).db.running = p.saved ∧
    (terminate s p.origin).pending = none := by
  rw [termination_running]
  change _ ∧ (onExit s p.origin).pending = none
  simp only [onExit,hp,localKey, and_self, if_true]
  exact ⟨restore_running,rfl⟩

theorem persistent_survives (hp : s.pending = some p) (persistent : p.token = some tok)
    (i : Sid) : (terminate s i).pending = some p ∧
      (terminate s i).db.running = s.db.running := by
  rw [termination_running]
  change (onExit s i).pending = some p ∧ _
  simp [onExit,hp,persistent]

theorem boot_local (hp : s.pending = some p) (localKey : p.token = none) (b : Bool) :
    (boot s b).db.running = p.saved ∧ (boot s b).pending = none := by
  simp [boot,hp,localKey,sync]

theorem boot_persistent (hp : s.pending = some p) (hk : p.token = some tok) :
    ((boot s true).pending = some p ∧ (boot s true).db.running = s.db.running) ∧
    ((boot s false).pending = none ∧ (boot s false).db.running = p.saved) := by
  simp [boot,hp,hk,sync]

/-- A successful nonpersistent confirm arriving *after* timeout is
    indistinguishable from a fresh plain commit. -/
theorem late_plain (live : i ∈ s.core.live) (permit : π i ≠ .reader)
    (access : contentOK (elapse s n) (π i) (.commit .plain none) = true)
    (hr : usable s.core.runLocks i = true) (hc : usable s.core.candLocks i = true)
    (hp : s.pending = some p) (due : p.left ≤ n) :
    ∃ u, Step π (elapse s n) (.rpc i (.commit .plain none)) .ok u ∧
         u.db.running = (elapse s n).db.candidate ∧ u.pending = none := by
  have hx : elapse s n = restore s p := by simp [elapse,hp,due]
  rw [hx] at access ⊢
  refine ⟨{ restore s p with db := sync (restore s p).db.candidate },?_,rfl,rfl⟩
  apply rpc_success (s := restore s p) live
  · simp [allowed,permit]
  · exact access
  · simp [dispatch,commit,restore,setRunning,hr,hc,accepts,plan,prepare,sync]

end Netconf
