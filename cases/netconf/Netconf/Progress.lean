import Netconf.Witnesses

namespace Netconf.Experiment

/-- Two reachable states in a cycle. The timer goes 2 → 1 → 2.
    There is one second of time progress on every other step. -/
def firstHalf : Nat → Bool
  | 0 => true
  | n+1 => !(firstHalf n)

def periodicState (n : Nat) : State :=
  if firstHalf n then after window else after (window ++ [.elapse 1])

def periodicInput (n : Nat) : Input :=
  if firstHalf n then .elapse 1 else cc

def periodicReply (n : Nat) : Reply :=
  if firstHalf n then .event else .ok

theorem periodic_steps (n : Nat) :
    Step policy (periodicState n) (periodicInput n) (periodicReply n) (periodicState (n+1)) := by
  cases h : firstHalf n <;>
    simp only [periodicState,periodicInput,periodicReply,firstHalf,h] <;> rfl

theorem periodic_time (n : Nat) : elapsed periodicInput (2*n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,elapsed,elapsed,ih]
    cases h : firstHalf (2*n) <;> simp only [periodicInput,firstHalf,h] <;> rfl

theorem perpetual_renewal :
    Reach policy (periodicState 0) ∧ Diverges periodicInput ∧
    (∀ n, Step policy (periodicState n) (periodicInput n) (periodicReply n) (periodicState (n+1))) ∧
    (∀ n, (periodicState n).pending ≠ none) := by
  refine ⟨trace_reachable window,fun n => ⟨2*n,Nat.le_of_eq (periodic_time n).symm⟩,
    periodic_steps,?_⟩
  intro n
  unfold periodicState
  split
  · exact Option.noConfusion
  · exact Option.noConfusion

/-- Valid infinite schedule of unsuccessful RPCs with no tick and no renewal. -/
theorem starved_clock :
    ∃ s, Reach policy s ∧ s.pending ≠ none ∧
      (∀ _ : Nat, Step policy s secondR (.error .inUse) s) ∧
      ¬renewal secondR (.error .inUse) ∧ ¬Diverges (fun _ => secondR) := by
  refine ⟨after window,trace_reachable _,by decide,fun _ => rfl,by simp [renewal,secondR],?_⟩
  intro time
  obtain ⟨n,hn⟩ := time 1
  have zero (m : Nat) : elapsed (fun _ => secondR) m = 0 := by
    induction m <;> simp_all [elapsed,cost,secondR]
  rw [zero] at hn
  contradiction

/-- A continuously open interval really can include an edit, an extension
    and a tick. The image from before the very first publish survives. -/
theorem nonempty_window :
    Window policy (after window) ⟨1,none,⟨0,0⟩,2⟩ (after (extension.take 8)) ⟨1,none,⟨0,0⟩,3⟩ := by
  have startW : Window policy (after window) ⟨1,none,⟨0,0⟩,2⟩ (after window) ⟨1,none,⟨0,0⟩,2⟩ :=
    .start rfl
  have w1 := startW.next (a := .elapse 1) (r := .event) (t := after (extension.take 5))
    (z := ⟨1,none,⟨0,0⟩,1⟩) rfl rfl
  have w2 := w1.next (a := .rpc 1 (.edit .candidate (.y 9))) (r := .ok)
    (t := after (extension.take 6)) (z := ⟨1,none,⟨0,0⟩,1⟩) rfl rfl
  have w3 := w2.next (a := .rpc 1 (.commit (.confirmed (some 5) none) none)) (r := .ok)
    (t := after (extension.take 7)) (z := ⟨1,none,⟨0,0⟩,5⟩) rfl rfl
  exact w3.next (a := .elapse 2) (r := .event) rfl rfl

end Netconf.Experiment
