import Netconf.Basic

/-! Executable semantics. Every input includes all choices of the environment.
No reachability, proof predicates or assertions are consulted by the server. -/
namespace Netconf

structure Config where
  x : Nat := 0
  y : Nat := 0
  deriving DecidableEq, BEq, Repr

inductive Patch where
  | x (v : Nat) | y (v : Nat) | replace (v : Config)
  deriving DecidableEq, Repr

def Patch.apply (c : Config) : Patch → Config
  | .x v => { c with x := v }
  | .y v => { c with y := v }
  | .replace v => v

structure DB where
  running : Config := {}
  candidate : Config := {}
  dirty : Bool := false
  deriving DecidableEq, BEq, Repr

def sync (v : Config) : DB := ⟨v,v,false⟩

/-- A clean, unlocked candidate tracks running. A locked snapshot or
    outstanding edits are kept until explicit synchronization. -/
def writeRunning (db : DB) (locks : List Sid) (v : Config) : DB :=
  if db.dirty = false ∧ locks = [] then sync v else { db with running := v }

def stage (db : DB) (v : Config) : DB :=
  { db with candidate := v, dirty := decide (v ≠ db.running) }

abbrev Token := Nat

structure Pending where
  origin : Sid
  token : Option Token
  saved : Config
  left : Nat
  deriving DecidableEq, BEq, Repr

structure State where
  core : Core := {}
  db : DB := {}
  pending : Option Pending := none
  deriving DecidableEq, BEq, Repr

inductive Role where
  | reader | xOnly | writer | admin
  deriving DecidableEq, Repr

abbrev Policy := Sid → Role

inductive Mode where
  | plain
  | confirmed (seconds : Option Nat) (persist : Option Token)
  deriving DecidableEq, Repr

inductive Rpc where
  | lock (d : Store)
  | unlock (d : Store)
  | edit (d : Store) (patch : Patch)
  | commit (mode : Mode) (persistId : Option Token)
  | discard
  | cancel (persistId : Option Token)
  | close
  | kill (victim : Sid)
  deriving DecidableEq, Repr

/-- Execution permission in a static, coarse-grained deployment profile. -/
def allowed (role : Role) : Rpc → Bool
  | .close => true
  | .kill _ => decide (role = .admin)
  | _ => decide (role ≠ .reader)

/-- The two leaves always exist. Under xOnly an explicit update may
    mention y, but cannot change it. Cleanup and discard have separate
    execution permissions. A supplied key never replaces a content check. -/
def contentOK (s : State) (role : Role) (op : Rpc) : Bool :=
  if role = .xOnly then
    match op with
    | .edit d patch =>
      let old := if d = .running then s.db.running else s.db.candidate
      decide ((patch.apply old).y = old.y)
    | .commit _ _ => decide (s.db.candidate.y = s.db.running.y)
    | .cancel _ => match s.pending with
      | some p => decide (p.saved.y = s.db.running.y)
      | none => true
    | _ => true
  else true

inductive Fault where
  | ready | invalid | failSecond
  deriving DecidableEq, Repr

inductive Error where
  | accessDenied | lockDenied (holder : Sid) | inUse | invalidValue
  | operationFailed | rollbackFailed
  deriving DecidableEq, Repr

inductive Reply where
  | ok | error (e : Error) | ignored | connected (i : Sid) | refused | event
  deriving DecidableEq, Repr

inductive Input where
  | hello (negotiated : Bool)
  | rpc (i : Sid) (op : Rpc) (fault : Fault := .ready)
  | lost (i : Sid)
  | elapse (seconds : Nat)
  | reboot (resumePersistent : Bool)
  deriving DecidableEq, Repr

def usable (xs : List Sid) (i : Sid) : Bool := xs.all (· == i)

def eligible (s : State) (i : Sid) : Store → Bool
  | .candidate => !s.db.dirty
  | .running => match s.pending with
    | none => true
    | some p => p.origin == i

def acquire (s : State) (i : Sid) (d : Store) : Except Error State :=
  match s.core.holders d with
  | j :: _ => .error (.lockDenied j)
  | [] => if eligible s i d then .ok { s with core := s.core.grant i d }
          else .error .inUse

def release (s : State) (i : Sid) (d : Store) : Except Error State :=
  if i ∈ s.core.holders d then
    .ok { s with core := s.core.release i d,
                 db := if d = .candidate then sync s.db.running else s.db }
  else .error .operationFailed

/-- Two writes in a private workspace. Neither field is observable until
    the enclosing transaction publishes the resulting configuration. -/
def prepare (old target : Config) (f : Fault) : Except Error Config :=
  if f = .invalid then .error .invalidValue
  else
    let scratch := { old with x := target.x }
    if f = .failSecond then .error .operationFailed
    else .ok { scratch with y := target.y }

def setRunning (s : State) (v : Config) : State :=
  { s with db := writeRunning s.db s.core.candLocks v }

def edit (s : State) (i : Sid) (d : Store) (a : Patch) (f : Fault) : Except Error State :=
  if usable (s.core.holders d) i then
    let old := if d = .running then s.db.running else s.db.candidate
    match prepare old (a.apply old) f with
    | .error e => .error e
    | .ok v => .ok (if d = .running then setRunning s v else { s with db := stage s.db v })
  else .error .inUse

def discard (s : State) (i : Sid) (f : Fault) : Except Error State :=
  if usable s.core.candLocks i then
    if f = .ready then .ok { s with db := sync s.db.running }
    else .error .rollbackFailed
  else .error .inUse

def matchesKey (p : Pending) (i : Sid) (key : Option Token) : Bool :=
  match p.token with
  | none => decide (p.origin = i ∧ key = none)
  | some t => decide (key = some t)

def accepts (pending : Option Pending) (i : Sid) (key : Option Token) : Bool :=
  match pending with
  | none => decide (key = none)
  | some p => matchesKey p i key

def defaultTime : Nat := 600
def maxTime : Nat := 4294967295

/-- An extension keeps the original rollback image, origin and token.
    This profile excludes re-keying while confirmation is outstanding. -/
def plan (s : State) (i : Sid) : Mode → Except Error (Option Pending)
  | .plain => .ok none
  | .confirmed duration newKey =>
    let n := duration.getD defaultTime
    if n = 0 ∨ maxTime < n then .error .invalidValue
    else match s.pending with
    | none => .ok (some ⟨i,newKey,s.db.running,n⟩)
    | some p => if newKey = none then .ok (some { p with left := n })
                else .error .invalidValue

def commit (s : State) (i : Sid) (m : Mode) (key : Option Token) (f : Fault) :
    Except Error State :=
  if usable s.core.runLocks i && usable s.core.candLocks i then
    if accepts s.pending i key then
      match plan s i m with
      | .error e => .error e
      | .ok next =>
        match prepare s.db.running s.db.candidate f with
        | .error e => .error e
        | .ok v => .ok { s with db := sync v, pending := next }
    else .error .invalidValue
  else .error .inUse

def restore (s : State) (p : Pending) : State :=
  { setRunning s p.saved with pending := none }

def cancel (s : State) (i : Sid) (key : Option Token) : Except Error State :=
  match s.pending with
  | none => .error .operationFailed
  | some p =>
    if matchesKey p i key then
      if usable s.core.runLocks i then .ok (restore s p) else .error .inUse
    else .error .invalidValue

def onExit (s : State) (i : Sid) : State :=
  match s.pending with
  | none => s
  | some p => if p.origin = i ∧ p.token = none then restore s p else s

/-- Roll back first, then discard a departing candidate holder's draft. -/
def terminate (s : State) (i : Sid) : State :=
  let t := onExit s i
  { t with core := s.core.disconnect i,
           db := if i ∈ s.core.candLocks then sync t.db.running else t.db }

def elapse (s : State) (n : Nat) : State :=
  match s.pending with
  | none => s
  | some p =>
    if p.left ≤ n then restore s p
    else { s with pending := some { p with left := p.left - n } }

/-- EID 5790. Reboot drops sessions and candidate work. The environment
    may resume a persistent timer, or elect restoration. -/
def boot (s : State) (resume : Bool) : State :=
  let cold : State := { core := s.core.restart, db := sync s.db.running }
  match s.pending with
  | none => cold
  | some p =>
    if resume && p.token.isSome then { cold with pending := some p }
    else { cold with db := sync p.saved }

def dispatch (s : State) (i : Sid) (f : Fault) : Rpc → Except Error State
  | .lock d => acquire s i d
  | .unlock d => release s i d
  | .edit d a => edit s i d a f
  | .commit m key => commit s i m key f
  | .discard => discard s i f
  | .cancel key => cancel s i key
  | .close => .ok (terminate s i)
  | .kill j =>
    if i ≠ j ∧ j ∈ s.core.live then .ok (terminate s j)
    else .error .invalidValue

def respond (s : State) : Except Error State → State × Reply
  | .ok t => (t,.ok)
  | .error e => (s,.error e)

def step (π : Policy) (s : State) : Input → State × Reply
  | .hello true => ({ s with core := s.core.connect },.connected (s.core.high + 1))
  | .hello false => (s,.refused)
  | .rpc i op f =>
    if i ∈ s.core.live then
      if allowed (π i) op && contentOK s (π i) op then respond s (dispatch s i f op)
      else (s,.error .accessDenied)
    else (s,.ignored)
  | .lost i => (terminate s i,.event)
  | .elapse n => (elapse s n,.event)
  | .reboot r => (boot s r,.event)

/-- Each label records the chosen input and observed reply. -/
def Step (π : Policy) (s : State) (a : Input) (r : Reply) (t : State) : Prop :=
  step π s a = (t,r)

inductive Reach (π : Policy) : State → Prop where
  | initial : Reach π {}
  | next {s a r t} : Reach π s → Step π s a r t → Reach π t

def run (π : Policy) (s : State) : List Input → State
  | [] => s
  | a :: as => run π (step π s a).1 as

end Netconf
