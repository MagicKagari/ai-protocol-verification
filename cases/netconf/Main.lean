import Netconf

open Netconf Netconf.Experiment

def cfg (v : Config) := s!"({v.x},{v.y})"
def optNat : Option Nat → String
  | none => "-"
  | some k => toString k

def describe (s : State) : String :=
  let p := match s.pending with
    | none => "-"
    | some q => s!"sid={q.origin} key={optNat q.token} saved={cfg q.saved} left={q.left}"
  let draft := if s.db.dirty then "*" else ""
  s!"R={cfg s.db.running} C={cfg s.db.candidate}{draft} live={s.core.live} locks={s.core.runLocks}/{s.core.candLocks} pending={p}"

def short (x : String) : String :=
  ["Netconf.","Input.","Rpc.","Patch.","Mode.","Store.","Reply.","Fault.","Error."].foldl
    (fun acc pref => acc.replace pref "") x

def showTrace (name : String) (acts : List Input) : IO Unit := do
  IO.println s!"\n[{name}]"
  let mut s : State := {}
  for a in acts do
    let (t,r) := step policy s a
    IO.println s!"{short ((repr a).pretty 500)} -> {short ((repr r).pretty 500)} | {describe t}"
    s := t

def showSearch : IO Unit := do
  let stats := experiment 5
  IO.println s!"Bounded enumeration after two hellos. Alphabet {alphabet.length}, depths 1..5."
  IO.println s!"Examined {stats.total} nonempty suffixes. Erased writes {stats.losses}. Replays {stats.replays}."
  unless stats.total == 111110 && stats.losses > 0 && stats.replays > 0 do
    throw (IO.userError "unexpected enumeration result")
  if let some xs := stats.shortestLoss then showTrace "shortest erasure" (start ++ xs)
  if let some xs := stats.shortestReplay then showTrace "shortest replay" (start ++ xs)

def main (args : List String) : IO Unit := do
  match args with
  | ["list"] => for (name,_) in casesToRun do IO.println name
  | ["search"] => showSearch
  | [] | ["all"] =>
    showSearch
    for (name,acts) in casesToRun do showTrace name acts
  | [name] =>
    if let some (_,acts) := casesToRun.find? (fun c => c.1 == name) then showTrace name acts
    else throw (IO.userError "unknown trace, use 'lake exe netconf list'")
  | _ => throw (IO.userError "usage: lake exe netconf [all|search|list|NAME]")
