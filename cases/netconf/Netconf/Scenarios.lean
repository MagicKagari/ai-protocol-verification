import Netconf.Model

/-! Reproducible experiments. Numbers are labels, including the token. -/
namespace Netconf.Experiment
open Input

def policy : Policy
  | 1 => .admin
  | 3 => .reader
  | 4 => .xOnly
  | _ => .writer

def start : List Input := [hello true,hello true]
def after (xs : List Input) := run policy {} xs

def x7 : Input := rpc 1 (.edit .candidate (.x 7))
def y9 : Input := rpc 2 (.edit .running (.y 9))
def cc : Input := rpc 1 (.commit (.confirmed (some 2) none) none)
def pc : Input := rpc 1 (.commit (.confirmed (some 2) (some 71)) none)
def plain : Input := rpc 1 (.commit .plain none)
def confirmBy2 : Input := rpc 2 (.commit .plain (some 71))
def cancelBy2 : Input := rpc 2 (.cancel (some 71))
def lockC : Input := rpc 1 (.lock .candidate)
def lockR : Input := rpc 1 (.lock .running)
def secondC : Input := rpc 2 (.lock .candidate)
def secondR : Input := rpc 2 (.lock .running)
def tick : Input := Input.elapse 2

def window := start ++ [x7,cc]
def persistent := start ++ [x7,pc]
def loss := window ++ [y9,tick]
def protectedWrite := start ++ [lockR,x7,cc,y9,tick]
def late := start ++ [lockC,x7,cc,tick,plain]
def replay := window ++ [lockC,tick,plain]
def cleared := window ++ [tick,plain]
def foreignReplay := window ++ [secondC,plain,tick,rpc 2 (.commit .plain none)]
def runningOnly := start ++ [lockR,x7,cc,secondC,plain,tick,rpc 2 (.unlock .candidate)]
def shared := start ++ [x7,secondC,rpc 2 (.edit .candidate (.y 9)),plain]
def blockedEdit := start ++ [lockC,x7,rpc 2 (.edit .candidate (.y 9)),rpc 2 .discard,
                               rpc 2 (.commit .plain none),rpc 1 (.unlock .candidate)]
def lockBeforeLoss := start ++ [lockC,lockR,x7,secondC,lost 1]
def lossBeforeLock := start ++ [lockC,lockR,x7,lost 1,secondC]
def guardedKill := start ++ [secondR,secondC,rpc 2 (.edit .candidate (.x 7)),
  rpc 2 (.commit (.confirmed (some 2) (some 71)) none),rpc 1 (.kill 2)]
def handoff := guardedKill ++ [lockR,rpc 1 (.cancel (some 72)),rpc 1 (.commit .plain (some 71))]
def extension := window ++ [Input.elapse 1,rpc 1 (.edit .candidate (.y 9)),
  rpc 1 (.commit (.confirmed (some 5) none) none),Input.elapse 2,Input.elapse 3]
def renewed := persistent ++ [rpc 1 .close,rpc 2 (.edit .candidate (.y 9)),
  rpc 2 (.commit (.confirmed none none) (some 71)),Input.elapse 599,cancelBy2]
def withChanges := persistent ++ [rpc 2 (.edit .candidate (.y 9))]
def confirmFirst := withChanges ++ [confirmBy2,tick]
def expireFirst := withChanges ++ [tick,confirmBy2]
def cancelFirst := persistent ++ [cancelBy2,tick]
def expireCancel := persistent ++ [tick,cancelBy2]
def localLoss := start ++ [lockC,lockR,x7,cc,rpc 2 (.cancel none),lost 1]
def bootResume := persistent ++ [reboot true,hello true,hello true,
  rpc 4 (.commit .plain (some 71))]
def bootRestore := persistent ++ [reboot false]
def faults := start ++ [hello false,hello true,rpc 3 (.edit .running (.x 9)),
  rpc 1 (.kill 1),rpc 1 (.edit .candidate (.replace ⟨7,9⟩)),
  rpc 1 (.commit .plain none) .invalid,rpc 1 (.commit .plain none) .failSecond,
  rpc 1 .discard .failSecond,rpc 1 (.commit (.confirmed (some 0) none) none),
  rpc 1 (.commit (.confirmed (some 4294967296) none) none),plain,rpc 1 .close,plain]

def four := start ++ [hello true,hello true]
def limitedEdit := rpc 4 (.edit .candidate (.x 7))
def limitedCommit := rpc 4 (.commit .plain none)
def mixed := four ++ [limitedEdit,rpc 2 (.edit .candidate (.y 9))]
def restricted := mixed ++ [limitedCommit,rpc 4 (.edit .running (.y 9)),rpc 4 .discard,
                              limitedEdit,limitedCommit]
def indirect := four ++ [limitedEdit,rpc 4 (.commit (.confirmed (some 2) none) none),
                          y9,rpc 4 (.cancel none),rpc 4 .close]

def casesToRun : List (String × List Input) := [
  ("restricted",restricted),("indirect",indirect),
  ("loss",loss),("protected-write",protectedWrite),("late",late),("replay",replay),("cleared",cleared),
  ("foreign-replay",foreignReplay),("running-only",runningOnly),("shared",shared),
  ("blocked-edit",blockedEdit),("lock-before-loss",lockBeforeLoss),("loss-before-lock",lossBeforeLock),
  ("handoff",handoff),("extension",extension),("renewed",renewed),("confirm-first",confirmFirst),
  ("expire-first",expireFirst),("cancel-first",cancelFirst),("expire-cancel",expireCancel),
  ("local-loss",localLoss),("boot-resume",bootResume),("boot-restore",bootRestore),("faults",faults)]

end Netconf.Experiment
