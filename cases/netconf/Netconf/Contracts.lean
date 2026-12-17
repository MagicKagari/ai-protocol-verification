import Netconf.Model

/-! Contracts derived from the executable semantics. No invariants assumed. -/
namespace Netconf

variable {π : Policy} {s t : State} {a : Input} {r : Reply}
  {i j : Sid} {op : Rpc} {f : Fault} {d : Store} {m : Mode}
  {key : Option Token} {e : Error} {p : Pending} {a' : Patch}

theorem reach_run (h : Reach π s) (as : List Input) : Reach π (run π s as) := by
  induction as generalizing s with
  | nil => exact h
  | cons a as ih =>
    apply ih
    exact Reach.next (a := a) (r := (step π s a).2) h rfl

theorem run_append (π : Policy) (s : State) (xs ys : List Input) :
    run π s (xs ++ ys) = run π (run π s xs) ys := by
  induction xs generalizing s <;> simp_all [run]

theorem rpc_ok (h : Step π s (.rpc i op f) .ok t) :
    i ∈ s.core.live ∧ allowed (π i) op = true ∧ dispatch s i f op = .ok t := by
  unfold Step at h
  simp only [step] at h
  split at h
  case isFalse => simp at h
  split at h
  case isFalse => simp at h
  cases he : dispatch s i f op <;> simp [he,respond] at h
  subst t
  exact ⟨by assumption,(Bool.and_eq_true_iff.mp (by assumption)).1,rfl⟩

theorem rpc_success (live : i ∈ s.core.live) (auth : allowed (π i) op = true)
    (access : contentOK s (π i) op = true)
    (h : dispatch s i f op = .ok t) : Step π s (.rpc i op f) .ok t := by
  simp [Step,step,live,auth,access,h,respond]

theorem no_session (h : i ∉ s.core.live) :
    Step π s (.rpc i op f) .ignored s := by simp [Step,step,h]

theorem denied (live : i ∈ s.core.live) (no : allowed (π i) op = false) :
    Step π s (.rpc i op f) (.error .accessDenied) s := by
  simp [Step,step,live,no]

theorem rpc_non_success (h : Step π s (.rpc i op f) r t) (bad : r ≠ .ok) :
    t = s := by
  simp only [Step,step] at h
  split at h
  · split at h
    · cases he : dispatch s i f op <;> simp [he,respond] at h
      · exact h.1.symm
      · exact False.elim (bad h.2.symm)
    · exact (Prod.mk.inj h).1.symm
  · exact (Prod.mk.inj h).1.symm

theorem error_stutters (h : Step π s a (.error e) t) : t = s := by
  cases a with
  | rpc => exact rpc_non_success h (by simp)
  | hello b => cases b <;> simp [Step,step] at h
  | _ => simp [Step,step] at h

theorem usable_iff (xs : List Sid) :
    usable xs i = true ↔ ∀ j ∈ xs, j = i := by simp [usable]

theorem blocked {xs : List Sid} (hj : j ∈ xs) (ne : j ≠ i) :
    usable xs i = false := by
  exact Bool.eq_false_iff.mpr fun h => ne ((usable_iff xs).mp h j hj)

theorem acquired (h : acquire s i d = .ok t) :
    s.core.holders d = [] ∧ eligible s i d = true ∧
    t = { s with core := s.core.grant i d } := by
  cases he : s.core.holders d <;> simp [acquire,he] at h
  split at h <;> simp_all

theorem released (h : release s i d = .ok t) :
    i ∈ s.core.holders d ∧ t = { s with core := s.core.release i d, db := if d = .candidate then sync s.db.running else s.db } := by
  unfold release at h
  split at h <;> simp_all

theorem prepared {u v w : Config} (h : prepare u v f = .ok w) :
    f = .ready ∧ w = v := by
  cases f <;> simp_all [prepare]
  exact h.symm

theorem edited (h : edit s i d a' f = .ok t) :
    usable (s.core.holders d) i = true ∧ f = .ready ∧
    t = (if d = .running then setRunning s (a'.apply s.db.running)
      else { s with db := stage s.db (a'.apply s.db.candidate) }) := by
  cases d <;> cases f <;> simp [edit,prepare] at h ⊢ <;> split at h <;> simp_all

theorem discarded (h : discard s i f = .ok t) :
    usable s.core.candLocks i = true ∧ f = .ready ∧
    t = { s with db := sync s.db.running } := by
  unfold discard at h
  split at h <;> try contradiction
  split at h <;> simp_all

theorem committed (h : commit s i m key f = .ok t) :
    usable s.core.runLocks i = true ∧ usable s.core.candLocks i = true ∧
    accepts s.pending i key = true ∧ f = .ready ∧
    ∃ next, plan s i m = .ok next ∧ t = { s with db := sync s.db.candidate, pending := next } := by
  unfold commit at h
  split at h <;> try contradiction
  rename_i locks
  split at h <;> try contradiction
  rename_i auth
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp locks
  cases hp : plan s i m with
  | error => simp [hp] at h
  | ok next =>
    cases hw : prepare s.db.running s.db.candidate f with
    | error => simp [hp,hw] at h
    | ok v =>
      obtain ⟨rfl,rfl⟩ := prepared hw
      simp [hp,hw] at h
      exact ⟨hr,hc,auth,rfl,next,rfl,h.symm⟩

theorem canceled (h : cancel s i key = .ok t) :
    ∃ q, s.pending = some q ∧ matchesKey q i key = true ∧
      usable s.core.runLocks i = true ∧ t = restore s q := by
  cases hp : s.pending with
  | none => simp [cancel,hp] at h
  | some q =>
    simp only [cancel,hp] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact ⟨q,rfl,by assumption,by assumption,(Except.ok.inj h).symm⟩

theorem commit_atomic (h : Step π s (.rpc i (.commit m key) f) r t) :
    (r = .ok ∧ f = .ready ∧ t.db.running = s.db.candidate ∧
       t.db.candidate = s.db.candidate ∧ t.db.dirty = false) ∨
    (r ≠ .ok ∧ t = s) := by
  by_cases success : r = .ok
  · subst r
    obtain ⟨_,_,_,hf,_,_,rfl⟩ := committed (rpc_ok h).2.2
    exact Or.inl ⟨rfl,hf,rfl,rfl,rfl⟩
  · exact Or.inr ⟨success,rpc_non_success h success⟩

theorem foreign_lock_commit (live : i ∈ s.core.live) (permit : π i ≠ .reader)
    (access : contentOK s (π i) (.commit m key) = true)
    (other : j ≠ i) (held : j ∈ s.core.holders d) :
    Step π s (.rpc i (.commit m key) f) (.error .inUse) s := by
  have block := blocked held other
  cases d <;> simp [Core.holders] at block <;>
    simp [Step,step,live,allowed,permit,access,dispatch,commit,block,respond]

theorem busy_lock (live : i ∈ s.core.live) (permit : π i ≠ .reader)
    {tail : List Sid} (held : s.core.holders d = j :: tail) :
    Step π s (.rpc i (.lock d) f) (.error (.lockDenied j)) s := by
  simp [Step,step,live,allowed,permit,contentOK,dispatch,acquire,held,respond]

theorem dirty_no_lock (dirty : s.db.dirty = true)
    (h : Step π s (.rpc i (.lock .candidate) f) .ok t) : False := by
  have ok := (acquired (rpc_ok h).2.2).2.1
  simp [eligible,dirty] at ok

theorem pending_lock_origin (hp : s.pending = some p)
    (h : Step π s (.rpc i (.lock .running) f) .ok t) : p.origin = i := by
  have ok := (acquired (rpc_ok h).2.2).2.1
  simpa [eligible,hp] using ok

theorem discard_sync (h : Step π s (.rpc i .discard f) .ok t) :
    t.db.running = s.db.running ∧ t.db.candidate = s.db.running ∧ t.db.dirty = false := by
  obtain ⟨_,_,rfl⟩ := discarded (rpc_ok h).2.2
  exact ⟨rfl,rfl,rfl⟩

theorem candidate_edit (h : Step π s (.rpc i (.edit .candidate a') f) .ok t) :
    t.db.running = s.db.running ∧ t.db.candidate = a'.apply s.db.candidate := by
  obtain ⟨_,_,rfl⟩ := edited (rpc_ok h).2.2
  exact ⟨rfl,rfl⟩

theorem unlock_discards (h : Step π s (.rpc i (.unlock .candidate) f) .ok t) :
    i ∈ s.core.candLocks ∧ t.db = sync s.db.running := by
  obtain ⟨hi,rfl⟩ := released (rpc_ok h).2.2
  exact ⟨hi,rfl⟩

end Netconf
