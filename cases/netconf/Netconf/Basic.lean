import Std

/-! Session and grant primitives. Grant tables are lists, so malformed states
with duplicate or competing owners are representable. See CoreProofs. -/
namespace Netconf

abbrev Sid := Nat

inductive Store where
  | running | candidate
  deriving DecidableEq, Repr, BEq

structure Core where
  high : Sid := 0
  live : List Sid := []
  runLocks : List Sid := []
  candLocks : List Sid := []
  deriving DecidableEq, Repr, BEq

namespace Core

def holders (c : Core) : Store → List Sid
  | .running => c.runLocks
  | .candidate => c.candLocks

/-- Successful server-side allocation after the hello exchange. -/
def connect (c : Core) : Core :=
  { c with high := c.high + 1, live := (c.high + 1) :: c.live }

/-- The caller checks the empty-grant, eligibility and session guards. -/
def grant (c : Core) (i : Sid) : Store → Core
  | .running => { c with runLocks := i :: c.runLocks }
  | .candidate => { c with candLocks := i :: c.candLocks }

def release (c : Core) (i : Sid) : Store → Core
  | .running => { c with runLocks := c.runLocks.filter (· != i) }
  | .candidate => { c with candLocks := c.candLocks.filter (· != i) }

def disconnect (c : Core) (i : Sid) : Core :=
  { (c.release i .running).release i .candidate with live := c.live.filter (· != i) }

def restart (c : Core) : Core := { high := c.high }

end Core
end Netconf
