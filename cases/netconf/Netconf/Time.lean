import Netconf.Confirmed

/-! Temporal properties. Wall time is an input, never an implicit fairness axiom. -/
namespace Netconf

def cost : Input → Nat
  | .elapse n => n
  | _ => 0

def renewal : Input → Reply → Prop
  | .rpc _ (.commit (.confirmed _ _) _) _, .ok => True
  | _, _ => False

structure SameWindow (p q : Pending) : Prop where
  saved : q.saved = p.saved
  origin : q.origin = p.origin
  token : q.token = p.token

def Accounting (p q : Pending) (a : Input) (r : Reply) : Prop :=
  SameWindow p q ∧ (¬renewal a r → q.left + cost a = p.left)

variable {π : Policy} {s t u : State} {a : Input} {r : Reply} {p q z : Pending}

theorem unchanged_window (eq : s.pending = t.pending)
    (hs : s.pending = some p) (ht : t.pending = some q)
    (zero : cost a = 0) : Accounting p q a r := by
  have h := Option.some.inj (hs.symm.trans (eq.trans ht))
  subst q
  exact ⟨⟨rfl,rfl,rfl⟩,by simp [zero]⟩

theorem exit_same {i : Sid} (h : (terminate s i).pending = some q) :
    s.pending = (terminate s i).pending := (exit_pending (s := s) (i := i) h).1.trans h.symm

/-- The image, origin and key cannot change while the window stays open,
    even through persistent reboots, extensions or unrelated failures. -/
theorem window_step (h : Step π s a r t)
    (hs : s.pending = some p) (ht : t.pending = some q) : Accounting p q a r := by
  cases a with
  | rpc i op f =>
    by_cases ok : r = .ok
    · subst r
      have hd := (rpc_ok h).2.2
      cases op with
      | lock =>
        obtain ⟨_,_,rfl⟩ := acquired hd
        exact unchanged_window rfl hs ht rfl
      | unlock =>
        obtain ⟨_,rfl⟩ := released hd
        exact unchanged_window rfl hs ht rfl
      | edit d a =>
        obtain ⟨_,_,rfl⟩ := edited hd
        exact unchanged_window (by split <;> rfl) hs ht rfl
      | discard =>
        obtain ⟨_,_,rfl⟩ := discarded hd
        exact unchanged_window rfl hs ht rfl
      | commit m k =>
        cases m with
        | plain => rw [(confirms h).1] at ht; contradiction
        | confirmed =>
          rw [(extends_window hs h).2.1] at ht
          cases ht
          exact ⟨⟨rfl,rfl,rfl⟩,fun no => False.elim (no trivial)⟩
      | cancel => rw [(cancel_rollback hs h).2] at ht; contradiction
      | close =>
        rw [close_terminates h] at ht
        exact unchanged_window (exit_same ht) hs ht rfl
      | kill =>
        rw [(kill_terminates h).2.2.2] at ht
        exact unchanged_window (exit_same ht) hs ht rfl
    · rw [rpc_non_success h ok] at ht
      exact unchanged_window rfl hs ht rfl
  | hello b =>
    cases b <;> simp [Step,step] at h <;> rw [← h.1] at ht <;>
      exact unchanged_window rfl hs ht rfl
  | lost i =>
    simp [Step,step] at h
    rw [← h.1] at ht
    exact unchanged_window (exit_same ht) hs ht rfl
  | reboot resume =>
    simp [Step,step] at h
    rw [← h.1] at ht
    simp only [boot,hs] at ht
    split at ht
    · cases ht
      exact ⟨⟨rfl,rfl,rfl⟩,fun _ => rfl⟩
    · contradiction
  | elapse n =>
    simp [Step,step] at h
    rw [← h.1] at ht
    by_cases due : p.left ≤ n
    · rw [(timeout_rollback hs due).2] at ht
      contradiction
    · rw [before_timeout hs (Nat.lt_of_not_ge due)] at ht
      cases ht
      exact ⟨⟨rfl,rfl,rfl⟩,fun _ => Nat.sub_add_cancel (Nat.le_of_not_ge due)⟩

/-- Reflexive-transitive closure restricted to prefixes with a continuous
    outstanding request. There is no bound on extension count or interleavings. -/
inductive Window (π : Policy) (s : State) (p : Pending) : State → Pending → Prop where
  | start : s.pending = some p → Window π s p s p
  | next {u q t z a r} : Window π s p u q → Step π u a r t →
      t.pending = some z → Window π s p t z

theorem window_history (w : Window π s p t q) :
    t.pending = some q ∧ SameWindow p q := by
  induction w with
  | start hs => exact ⟨hs,rfl,rfl,rfl⟩
  | next _ h ht ih =>
    have ok := (window_step h ih.1 ht).1
    exact ⟨ht,ok.saved.trans ih.2.saved,ok.origin.trans ih.2.origin,ok.token.trans ih.2.token⟩

theorem sequence_rollback {i : Sid} {duration : Option Nat} {key k : Option Token}
    {f : Fault} {n : Nat}
    (idle : s.pending = none)
    (first : Step π s (.rpc i (.commit (.confirmed duration key) k) f) .ok u)
    (opened : u.pending = some p)
    (w : Window π u p t q) (due : q.left ≤ n) :
    (elapse t n).db.running = s.db.running ∧ (elapse t n).pending = none := by
  obtain ⟨tq,stable⟩ := window_history w
  have orig := Option.some.inj (opened.symm.trans (opens_window idle first).2.1)
  obtain ⟨value,clear⟩ := timeout_rollback tq due
  exact ⟨value.trans (stable.saved.trans (congrArg Pending.saved orig)),clear⟩

def elapsed (inputs : Nat → Input) : Nat → Nat
  | 0 => 0
  | n + 1 => elapsed inputs n + cost (inputs n)

def Diverges (inputs : Nat → Input) : Prop :=
  ∀ bound, ∃ n, bound ≤ elapsed inputs n

/-- Conditional liveness. Time must advance without bound. After the chosen
    start point, successful renewals are excluded while the window is open.
    Clearing may be by confirmation, cancellation, loss, reboot or timeout. -/
theorem eventually_clear (states : Nat → State) (inputs : Nat → Input)
    (replies : Nat → Reply) (initial : (states 0).pending = some p)
    (steps : ∀ n, Step π (states n) (inputs n) (replies n) (states (n+1)))
    (time : Diverges inputs)
    (noRenew : ∀ n, (states n).pending ≠ none → ¬renewal (inputs n) (replies n)) :
    ∃ n, (states n).pending = none := by
  apply Classical.byContradiction
  intro never
  have ticket (n : Nat) : ∃ q, (states n).pending = some q := by
    cases h : (states n).pending with
    | none => exact False.elim (never ⟨n,h⟩)
    | some q => exact ⟨q,rfl⟩
  have balance (n : Nat) : ∀ q, (states n).pending = some q →
      q.left + elapsed inputs n = p.left := by
    induction n with
    | zero =>
      intro q h
      rw [Option.some.inj (h.symm.trans initial)]
      rfl
    | succ n ih =>
      intro q h
      obtain ⟨z,hz⟩ := ticket n
      have eq := (window_step (steps n) hz h).2 (noRenew n (by simp [hz]))
      have prev := ih z hz
      rw [elapsed]
      omega
  obtain ⟨n,large⟩ := time (p.left + 1)
  obtain ⟨q,hq⟩ := ticket n
  have eq := balance n q hq
  omega

end Netconf
