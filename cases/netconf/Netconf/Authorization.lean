import Netconf.Isolation

/-! Provenance is a history property. The close RPC is legal even for a
reader, so its noninterference is not immediate from the dispatch guard. -/
namespace Netconf

structure Provenance (π : Policy) (s : State) : Prop where
  locks : ∀ d i, i ∈ s.core.holders d → π i ≠ .reader
  issuer : ∀ p, s.pending = some p → π p.origin ≠ .reader

variable {π : Policy} {s t : State} {a : Input} {r : Reply} {i : Sid}
  {op : Rpc} {f : Fault}

theorem exit_provenance (h : Provenance π s) : Provenance π (terminate s i) :=
  ⟨fun d j hj => h.locks d j (((termination_locks s i j d).1.mp hj).1),
   fun q hq => h.issuer q ((exit_same hq).trans hq)⟩

theorem rpc_provenance (v : Provenance π s)
    (h : Step π s (.rpc i op f) .ok t) : Provenance π t := by
  obtain ⟨_,auth,hd⟩ := rpc_ok h
  cases op with
  | lock target =>
    obtain ⟨_,_,rfl⟩ := acquired hd
    simp [allowed] at auth
    refine ⟨?_,v.issuer⟩
    intro d j hj
    have use := v.locks d j
    cases d <;> cases target <;> simp [Core.holders,Core.grant] at hj use
    · rcases hj with rfl | hj
      · exact auth
      · exact use hj
    · exact use hj
    · exact use hj
    · rcases hj with rfl | hj
      · exact auth
      · exact use hj
  | unlock target =>
    obtain ⟨_,rfl⟩ := released hd
    refine ⟨?_,v.issuer⟩
    intro d j hj
    apply v.locks d
    cases d <;> cases target <;> simp_all [Core.holders,Core.release]
  | edit =>
    obtain ⟨_,_,rfl⟩ := edited hd
    split <;> exact ⟨v.locks,v.issuer⟩
  | discard =>
    obtain ⟨_,_,rfl⟩ := discarded hd
    exact ⟨v.locks,v.issuer⟩
  | commit m key =>
    obtain ⟨_,_,_,_,next,_,rfl⟩ := committed hd
    refine ⟨v.locks,?_⟩
    intro q hq
    cases hp : s.pending with
    | some p =>
      rw [(window_step h hp hq).1.origin]
      exact v.issuer _ hp
    | none =>
      cases m with
      | plain => rw [(confirms h).1] at hq; contradiction
      | confirmed =>
        rw [(opens_window hp h).2.1] at hq
        cases hq
        simpa [allowed] using auth
  | cancel =>
    obtain ⟨_,_,_,_,rfl⟩ := canceled hd
    exact ⟨v.locks,by simp [restore]⟩
  | close =>
    rw [close_terminates h]
    exact exit_provenance v
  | kill =>
    rw [(kill_terminates h).2.2.2]
    exact exit_provenance v

theorem provenance_step (v : Provenance π s) (h : Step π s a r t) : Provenance π t := by
  cases a with
  | rpc =>
    by_cases ok : r = .ok
    · subst r
      exact rpc_provenance v h
    · rw [rpc_non_success h ok]
      exact v
  | hello b =>
    cases b <;> simp [Step,step] at h <;> rw [← h.1]
    · exact v
    · refine ⟨?_,v.issuer⟩
      intro d j
      cases d
      · exact v.locks .running j
      · exact v.locks .candidate j
  | lost =>
    simp [Step,step] at h
    rw [← h.1]
    exact exit_provenance v
  | reboot b =>
    simp [Step,step] at h
    rw [← h.1]
    have fresh (x : DB) (o : Option Pending)
        (keep : ∀ p, o = some p → s.pending = some p) :
        Provenance π ⟨s.core.restart,x,o⟩ := by
      exact ⟨by intro d; cases d <;> simp [Core.holders,Core.restart],
        fun p hp => v.issuer p (keep p hp)⟩
    cases hp : s.pending with
    | none => exact (by simp only [boot,hp]; apply fresh; simp)
    | some p =>
      simp only [boot,hp]
      split <;> apply fresh <;> simp [hp]
  | elapse n =>
    simp [Step,step] at h
    rw [← h.1]
    cases hp : s.pending with
    | none => simpa [elapse,hp] using v
    | some p =>
      simp only [elapse,hp]
      split
      · exact ⟨v.locks,by simp [restore]⟩
      · exact ⟨v.locks,by intro q hq; cases hq; exact v.issuer p hp⟩

theorem provenance (h : Reach π s) : Provenance π s := by
  induction h with
  | initial => exact ⟨by intro d; cases d <;> simp [Core.holders],by simp⟩
  | next _ h ih => exact provenance_step ih h

/-- Includes legal reader closes, denials, and packets on dead sessions. -/
theorem reader_safe (reach : Reach π s) (role : π i = .reader)
    (h : Step π s (.rpc i op f) r t) : t.db = s.db ∧ t.pending = s.pending := by
  by_cases ok : r = .ok
  · subst r
    have a := (rpc_ok h).2.1
    cases op <;> simp [role,allowed] at a
    rw [close_terminates h]
    have v := provenance reach
    have free : i ∉ s.core.candLocks := fun mem => v.locks .candidate i mem role
    have stay : onExit s i = s := by
      cases hp : s.pending with
      | none => simp [onExit,hp]
      | some p =>
        have ne : p.origin ≠ i := by
          intro eq
          apply v.issuer p hp
          rw [eq,role]
        simp [onExit,hp,ne]
    simp [terminate,stay,free]
  · rw [rpc_non_success h ok]
    exact ⟨rfl,rfl⟩

theorem modification_authorized (reach : Reach π s)
    (h : Step π s (.rpc i op f) r t) (change : t.db ≠ s.db) :
    i ∈ s.core.live ∧ π i ≠ .reader ∧ allowed (π i) op = true ∧ r = .ok := by
  by_cases ok : r = .ok
  · subst r
    exact ⟨(rpc_ok h).1,fun role => change (reader_safe reach role h).1,(rpc_ok h).2.1,rfl⟩
  · exact False.elim (change (congrArg State.db (rpc_non_success h ok)))

theorem data_permission (h : Step π s (.rpc i op f) .ok t) :
    contentOK s (π i) op = true := by
  obtain ⟨live,allowedOp,done⟩ := rpc_ok h
  by_cases yes : contentOK s (π i) op = true
  · exact yes
  · simp [Step,step,live,allowedOp,yes] at h

theorem restricted_commit {m : Mode} {key : Option Token}
    (role : π i = .xOnly) (h : Step π s (.rpc i (.commit m key) f) r t) :
    t.db.running.y = s.db.running.y := by
  rcases commit_atomic h with ⟨rfl,_,post,_⟩ | ⟨_,rfl⟩
  · rw [post]
    simpa [role,contentOK] using data_permission h
  · rfl

theorem restricted_edit {d : Store} {patch : Patch}
    (role : π i = .xOnly) (h : Step π s (.rpc i (.edit d patch) f) r t) :
    (value t d).y = (value s d).y := by
  by_cases ok : r = .ok
  · subst r
    have auth := data_permission h
    obtain ⟨_,_,rfl⟩ := edited (rpc_ok h).2.2
    cases d <;> simpa [role,contentOK,value,setRunning,stage] using auth
  · rw [rpc_non_success h ok]

theorem restricted_cancel {key : Option Token} (role : π i = .xOnly)
    (h : Step π s (.rpc i (.cancel key) f) r t) :
    t.db.running.y = s.db.running.y := by
  by_cases ok : r = .ok
  · subst r
    obtain ⟨q,hp,_,_,_⟩ := canceled (rpc_ok h).2.2
    rw [(cancel_rollback hp h).1]
    simpa [role,contentOK,hp] using data_permission h
  · rw [rpc_non_success h ok]

theorem forbidden_publish {m : Mode} {key : Option Token}
    (live : i ∈ s.core.live) (role : π i = .xOnly)
    (delta : s.db.candidate.y ≠ s.db.running.y) :
    Step π s (.rpc i (.commit m key) f) (.error .accessDenied) s := by
  simp [Step,step,live,role,contentOK,delta]

end Netconf
