import Netconf.Authorization
import Netconf.Search

/-! These finite witnesses reduce in the kernel. All runs start from the
    empty initial state. No evaluator or native decision oracle is trusted. -/
namespace Netconf

/-- Exact criterion given a successful ordinary commit immediately after
    expiry. It can also be satisfied by a coincidentally equal snapshot. -/
theorem late_safe_iff {π : Policy} {s t : State} {p : Pending} {n : Nat} {i : Sid}
    (hp : s.pending = some p) (due : p.left ≤ n)
    (ok : Step π (elapse s n) (.rpc i (.commit .plain none)) .ok t) :
    t.db.running = p.saved ↔
      (s.db.dirty = false ∧ s.core.candLocks = []) ∨ s.db.candidate = p.saved := by
  rw [(confirms ok).2]
  simp only [elapse,hp,if_pos due,restore,setRunning,sync,writeRunning]
  split <;> simp_all

namespace Experiment
open Input

def reply (xs : List Input) (a : Input) := (step policy (after xs) a).2

theorem trace_reachable (xs : List Input) : Reach policy (after xs) :=
  reach_run Reach.initial xs

theorem lost_write_exists :
    ∃ s t u : State, Reach policy s ∧ s.pending = some ⟨1,none,⟨0,0⟩,2⟩ ∧
    s.db.running = ⟨7,0⟩ ∧ Step policy s y9 .ok t ∧ t.db.running = ⟨7,9⟩ ∧
    Step policy t tick .event u ∧ u.db.running = ⟨0,0⟩ ∧ u.pending = none :=
  ⟨after window, after (window ++ [y9]), after loss, trace_reachable _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem replay_exists :
    ∃ s t u : State, Reach policy s ∧ s.pending = some ⟨1,none,⟨0,0⟩,2⟩ ∧
    s.db.running = ⟨7,0⟩ ∧ s.core.candLocks = [1] ∧ Step policy s tick .event t ∧
    t.db.running = ⟨0,0⟩ ∧ t.db.candidate = ⟨7,0⟩ ∧ t.db.dirty = false ∧
    Step policy t plain .ok u ∧ u.db.running = ⟨7,0⟩ ∧ u.pending = none :=
  ⟨after (window ++ [lockC]),after (window ++ [lockC,tick]),after replay,
   trace_reachable _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem clean_alone_insufficient :
    ¬∀ s, Reach policy s → s.db.dirty = false → s.db.candidate = s.db.running := by
  intro h
  have eq := h (after (window ++ [lockC,tick])) (trace_reachable _) rfl
  have impossible : (7 : Nat) = 0 := congrArg Config.x eq
  contradiction

theorem lock_and_refresh_controls :
    reply (start ++ [lockR,x7,cc]) y9 = .error .inUse ∧
    (after protectedWrite).db.running = ⟨0,0⟩ ∧
    (after late).db.running = ⟨7,0⟩ ∧ (after cleared).db.running = ⟨0,0⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem cross_session_replay :
    reply (window ++ [secondC]) plain = .error .inUse ∧
    (after (window ++ [secondC,plain,tick])).db.running = ⟨0,0⟩ ∧
    reply (window ++ [secondC,plain,tick]) (rpc 2 (.commit .plain none)) = .ok ∧
    (after foreignReplay).db.running = ⟨7,0⟩ := ⟨rfl,rfl,rfl,rfl⟩

theorem running_lock_not_enough :
    (after (start ++ [lockR,x7,cc,secondC])).core.runLocks = [1] ∧
    (after (start ++ [lockR,x7,cc,secondC])).core.candLocks = [2] ∧
    reply (start ++ [lockR,x7,cc,secondC]) plain = .error .inUse ∧
    (after runningOnly).db = sync ⟨0,0⟩ := ⟨rfl,rfl,rfl,rfl⟩

theorem shared_draft :
    reply (start ++ [x7]) secondC = .error .inUse ∧
    reply (start ++ [x7,secondC]) (rpc 2 (.edit .candidate (.y 9))) = .ok ∧
    (after shared).db.running = ⟨7,9⟩ ∧
    (after blockedEdit).db = sync ⟨0,0⟩ := ⟨rfl,rfl,rfl,rfl⟩

theorem lock_race :
    reply (start ++ [lockC,lockR,x7]) secondC = .error (.lockDenied 1) ∧
    (after lockBeforeLoss).core.candLocks = [] ∧
    reply (start ++ [lockC,lockR,x7,lost 1]) secondC = .ok ∧
    (after lossBeforeLock).core.candLocks = [2] ∧
    (after lossBeforeLock).core.runLocks = [] ∧
    (after lossBeforeLock).db = sync ⟨0,0⟩ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem detached_owner :
    ∃ s : State, Reach policy s ∧ s.pending = some ⟨2,some 71,⟨0,0⟩,2⟩ ∧
      s.core.live = [1] ∧ s.core.runLocks = [] ∧ s.core.candLocks = [] ∧
      Step policy s lockR (.error .inUse) s ∧
      Step policy s (rpc 1 (.cancel (some 72))) (.error .invalidValue) s ∧
      Step policy s (rpc 1 (.commit .plain (some 71))) .ok (after handoff) ∧
      (after handoff).pending = none ∧ (after handoff).db.running = ⟨7,0⟩ :=
  ⟨after guardedKill,trace_reachable _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem key_is_necessary_not_sufficient :
    reply persistent (rpc 1 (.cancel none)) = .error .invalidValue ∧
    reply persistent (rpc 1 (.commit .plain none)) = .error .invalidValue ∧
    reply persistent (rpc 1 (.commit .plain (some 72))) = .error .invalidValue ∧
    reply (start ++ [lockR,x7,pc]) confirmBy2 = .error .inUse ∧
    reply (start ++ [lockR,x7,pc]) cancelBy2 = .error .inUse ∧
    reply (persistent ++ [hello true]) (rpc 3 (.cancel (some 71))) = .error .accessDenied ∧
    reply persistent cancelBy2 = .ok := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem confirmation_race :
    reply withChanges confirmBy2 = .ok ∧ (after confirmFirst).db.running = ⟨7,9⟩ ∧
    reply (withChanges ++ [tick]) confirmBy2 = .error .invalidValue ∧
    (after expireFirst).db.running = ⟨0,0⟩ ∧ (after expireFirst).db.candidate = ⟨7,9⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem cancellation_race :
    reply persistent cancelBy2 = .ok ∧
    reply (persistent ++ [tick]) cancelBy2 = .error .operationFailed ∧
    after cancelFirst = after expireCancel := ⟨rfl,rfl,rfl⟩

theorem local_and_persistent :
    reply window (rpc 2 (.cancel none)) = .error .invalidValue ∧
    reply window (rpc 2 (.commit .plain none)) = .error .invalidValue ∧
    (after localLoss).db = sync ⟨0,0⟩ ∧ (after localLoss).pending = none ∧
    (after (persistent ++ [rpc 1 .close])).pending = some ⟨1,some 71,⟨0,0⟩,2⟩ ∧
    (after bootResume).db.running = ⟨7,0⟩ ∧ (after bootResume).pending = none ∧
    (after bootRestore).db.running = ⟨0,0⟩ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem extended_image :
    (after (extension.take 8)).pending = some ⟨1,none,⟨0,0⟩,3⟩ ∧
    (after (extension.take 8)).db.running = ⟨7,9⟩ ∧
    (after extension).db.running = ⟨0,0⟩ ∧
    (after (renewed.take 7)).pending = some ⟨1,some 71,⟨0,0⟩,600⟩ ∧
    (after (renewed.take 8)).pending = some ⟨1,some 71,⟨0,0⟩,1⟩ ∧
    (after renewed).db.running = ⟨0,0⟩ := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem failure_witness :
    ∃ s : State, Reach policy s ∧ s.db.candidate = ⟨7,9⟩ ∧ s.db.running = ⟨0,0⟩ ∧
      Step policy s (rpc 1 (.commit .plain none) .failSecond) (.error .operationFailed) s ∧
      Step policy s (rpc 1 (.commit .plain none) .invalid) (.error .invalidValue) s ∧
      Step policy s (rpc 1 .discard .failSecond) (.error .rollbackFailed) s ∧
      Step policy s (rpc 1 .discard) .ok (after start) ∧
      Step policy s plain .ok (after shared) :=
  ⟨after (start ++ [rpc 1 (.edit .candidate (.replace ⟨7,9⟩))]),trace_reachable _,
   rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem boundary_rejections :
    reply start (hello false) = .refused ∧ reply start (rpc 1 (.kill 1)) = .error .invalidValue ∧
    reply (start ++ [hello true]) (rpc 3 (.edit .running (.x 9))) = .error .accessDenied ∧
    reply start (rpc 1 (.commit (.confirmed (some 0) none) none)) = .error .invalidValue ∧
    reply start (rpc 1 (.commit (.confirmed (some 4294967296) none) none)) = .error .invalidValue ∧
    reply (start ++ [rpc 1 .close]) plain = .ignored := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem restricted_writer :
    (after mixed).db.candidate = ⟨7,9⟩ ∧
    reply mixed limitedCommit = .error .accessDenied ∧
    reply mixed (rpc 4 (.edit .running (.y 9))) = .error .accessDenied ∧
    (after restricted).db.running = ⟨7,0⟩ ∧
    reply (four ++ [limitedEdit]) limitedCommit = .ok := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Automatic session cleanup can restore y even though an explicit
    request from the same restricted user to cancel would be denied. -/
theorem indirect_restore :
    ∃ s, Reach policy s ∧ policy 4 = .xOnly ∧ s.db.running = ⟨7,9⟩ ∧
      Step policy s (.rpc 4 (.cancel none)) (.error .accessDenied) s ∧
      Step policy s (.rpc 4 .close) .ok (after indirect) ∧
      (after indirect).db.running = ⟨0,0⟩ :=
  ⟨after (indirect.take 7),trace_reachable _,rfl,rfl,rfl,rfl,rfl⟩

end Experiment
end Netconf
