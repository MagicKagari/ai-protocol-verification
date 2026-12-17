import Netconf.Scenarios

/-! Bounded experiment, independent of all correctness proofs.
    Enumerate *every* word through depth five, including errors and stutters. -/
namespace Netconf.Experiment
open Input

def alphabet : List Input := [x7,cc,lockC,secondC,lockR,secondR,y9,tick,plain,rpc 2 (.commit .plain none)]

structure Edge where
  src : State
  label : Input
  reply : Reply
  dst : State

/-- Histories are newest first. Match a real, disjoint-field direct write,
    immediately followed by a rollback which erases it. -/
def erased : List Edge → Bool
  | ⟨_,.elapse _,_,afterTick⟩ :: ⟨before,.rpc 2 (.edit .running (.y _)) _,.ok,mid⟩ :: _ =>
    match before.pending with
    | none => false
    | some p => p.origin == 1 && p.saved.x != before.db.running.x &&
        before.db.running.y == p.saved.y && mid.db.running.y != before.db.running.y &&
        afterTick.pending.isNone && afterTick.db.running == p.saved
  | _ => false

/-- The expiry really restored an old image. The very next operation
    publishes the entire tentative image again, with no intervening edit. -/
def replayed : List Edge → Bool
  | ⟨mid,.rpc _ (.commit .plain none) _,.ok,last⟩ :: ⟨before,.elapse _,_,_⟩ :: _ =>
    match before.pending with
    | none => false
    | some p => before.db.running != p.saved && mid.pending.isNone &&
        mid.db.running == p.saved && last.db.running == before.db.running
  | _ => false

structure Stats where
  total : Nat := 0
  losses : Nat := 0
  replays : Nat := 0
  shortestLoss : Option (List Input) := none
  shortestReplay : Option (List Input) := none

def best (old : Option (List Input)) (hist : List Edge) : Option (List Input) :=
  if old.any (fun xs => xs.length ≤ hist.length) then old
  else some (hist.reverse.map Edge.label)

def tally (acc : Stats) (hist : List Edge) : Stats :=
  let a := { acc with total := acc.total + 1 }
  let b := if erased hist then { a with losses := a.losses + 1, shortestLoss := best a.shortestLoss hist }
           else a
  if replayed hist then { b with replays := b.replays + 1, shortestReplay := best b.shortestReplay hist }
  else b

def search (s : State) (hist : List Edge) (acc : Stats) : Nat → Stats
  | 0 => acc
  | n+1 =>
    alphabet.foldl (fun a label =>
      let (t,r) := step policy s label
      let h := Edge.mk s label r t :: hist
      search t h (tally a h) n) acc

def experiment (depth : Nat) := search (after start) [] {} depth

end Netconf.Experiment
