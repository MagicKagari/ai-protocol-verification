import Netconf.CoreProofs
import Netconf.Contracts

/-! Inductive state invariants for the combined transition system. -/
namespace Netconf

def Tracks (db : DB) (xs : List Sid) : Prop :=
  db.dirty = false → xs = [] → db.candidate = db.running

structure PendingOK (c : Core) (p : Pending) : Prop where
  time : 0 < p.left ∧ p.left ≤ maxTime
  localLive : p.token = none → p.origin ∈ c.live
  compatible : ∀ j ∈ c.runLocks, p.origin = j

structure Valid (s : State) : Prop where
  core : s.core.Valid
  data : Tracks s.db s.core.candLocks
  ticket : ∀ p, s.pending = some p → PendingOK s.core p

variable {π : Policy} {s t : State} {i j : Sid} {a : Input} {r : Reply}
  {op : Rpc} {f : Fault} {d : Store} {p : Pending} {m : Mode} {key : Option Token}

theorem sync_tracks (v : Config) (xs : List Sid) : Tracks (sync v) xs :=
  fun _ _ => rfl

theorem running_tracks (db : DB) (xs : List Sid) (v : Config) :
    Tracks (writeRunning db xs v) xs := by
  unfold writeRunning
  split
  · exact sync_tracks _ _
  · rename_i h
    exact fun h1 h2 => False.elim (h ⟨h1,h2⟩)

theorem stage_tracks (db : DB) (xs : List Sid) (v : Config) : Tracks (stage db v) xs := by
  simp [Tracks,stage]
  exact fun h _ => h

theorem valid_initial : Valid {} := by
  exact ⟨Core.empty_valid,fun _ _ => rfl,by simp⟩

theorem valid_connect (v : Valid s) : Valid { s with core := s.core.connect } := by
  refine ⟨Core.valid_connect v.core,v.data,?_⟩
  intro q h
  have ok := v.ticket q h
  exact ⟨ok.time,fun ht => List.mem_cons_of_mem _ (ok.localLive ht),ok.compatible⟩

theorem valid_acquire (v : Valid s) (live : i ∈ s.core.live)
    (h : acquire s i d = .ok t) : Valid t := by
  obtain ⟨free,allow,rfl⟩ := acquired h
  refine ⟨Core.valid_grant v.core live free,?_,?_⟩
  · cases d
    · exact v.data
    · simp [Tracks,Core.grant]
  · intro q hq
    have ok := v.ticket q hq
    cases d
    · refine ⟨ok.time,ok.localLive,?_⟩
      change s.pending = some q at hq
      simp [eligible,hq] at allow
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact allow
      · exact ok.compatible k hk
    · exact ⟨ok.time,ok.localLive,ok.compatible⟩

theorem valid_release (v : Valid s) (h : release s i d = .ok t) : Valid t := by
  obtain ⟨_,rfl⟩ := released h
  refine ⟨Core.valid_release v.core,?_,?_⟩
  · cases d
    · exact v.data
    · exact sync_tracks _ _
  · intro q hq
    have ok := v.ticket q hq
    cases d
    · exact ⟨ok.time,ok.localLive,fun k hk => ok.compatible k (List.mem_filter.mp hk).1⟩
    · exact ⟨ok.time,ok.localLive,ok.compatible⟩

theorem valid_restore (v : Valid s) : Valid (restore s p) :=
  ⟨v.core,running_tracks _ _ _,by simp [restore]⟩

@[simp] theorem onExit_core : (onExit s i).core = s.core := by
  unfold onExit
  split
  · rfl
  · split <;> rfl

theorem exit_pending (h : (onExit s i).pending = some p) :
    s.pending = some p ∧ ¬(p.origin = i ∧ p.token = none) := by
  cases hp : s.pending with
  | none => simp [onExit,hp] at h
  | some q =>
    simp only [onExit,hp] at h
    split at h
    · contradiction
    · rw [hp] at h
      cases h
      exact ⟨rfl,by assumption⟩

theorem valid_terminate (v : Valid s) : Valid (terminate s i) := by
  have data : Tracks (onExit s i).db s.core.candLocks := by
    unfold onExit
    split
    · exact v.data
    · split
      · exact running_tracks _ _ _
      · exact v.data
  refine ⟨Core.valid_disconnect v.core,?_,?_⟩
  · simp only [terminate]
    split
    · exact sync_tracks _ _
    · rename_i hi
      intro hd hempty
      apply data hd
      change s.core.candLocks.filter (· != i) = [] at hempty
      cases he : s.core.candLocks with
      | nil => rfl
      | cons k ks =>
        rw [he] at hi hempty
        have ne : k ≠ i := fun e => hi (List.mem_cons.mpr (Or.inl e.symm))
        simp [ne] at hempty
  · intro q hq
    obtain ⟨old,stay⟩ := exit_pending (s := s) (i := i) (p := q) hq
    have ok := v.ticket q old
    refine ⟨ok.time,?_,fun k hk => ok.compatible k (List.mem_filter.mp hk).1⟩
    intro localKey
    exact Core.disconnect_live.mpr ⟨ok.localLive localKey,fun he => stay ⟨he,localKey⟩⟩

theorem plan_valid (v : Valid s) (live : i ∈ s.core.live)
    (useR : usable s.core.runLocks i = true) (h : plan s i m = .ok (some p)) :
    PendingOK s.core p := by
  cases m with
  | plain => simp [plan] at h
  | confirmed duration newKey =>
    simp only [plan] at h
    split at h
    · contradiction
    · rename_i legal
      have bounds : 0 < duration.getD defaultTime ∧ duration.getD defaultTime ≤ maxTime := by
        omega
      cases old : s.pending with
      | none =>
        simp [old] at h
        subst p
        exact ⟨bounds,fun _ => live,fun j hj => ((usable_iff _).mp useR j hj).symm⟩
      | some q =>
        simp only [old] at h
        split at h
        · simp at h
          subst p
          have ok := v.ticket q old
          exact ⟨bounds,ok.localLive,ok.compatible⟩
        · contradiction

theorem valid_rpc (v : Valid s) (h : Step π s (.rpc i op f) .ok t) : Valid t := by
  obtain ⟨live,_,done⟩ := rpc_ok h
  cases op with
  | lock => exact valid_acquire v live done
  | unlock => exact valid_release v done
  | edit d a =>
    obtain ⟨_,_,rfl⟩ := edited done
    split
    · exact ⟨v.core,running_tracks _ _ _,v.ticket⟩
    · exact ⟨v.core,stage_tracks _ _ _,v.ticket⟩
  | commit m key =>
    obtain ⟨useR,_,_,_,next,hp,rfl⟩ := committed done
    refine ⟨v.core,sync_tracks _ _,?_⟩
    intro q hq
    change next = some q at hq
    subst next
    exact plan_valid (s := s) v live useR hp
  | discard =>
    obtain ⟨_,_,rfl⟩ := discarded done
    exact ⟨v.core,sync_tracks _ _,v.ticket⟩
  | cancel =>
    obtain ⟨q,_,_,_,rfl⟩ := canceled done
    exact valid_restore v
  | close =>
    simp [dispatch] at done
    subst t
    exact valid_terminate v
  | kill j =>
    simp only [dispatch] at done
    split at done
    · cases done
      exact valid_terminate v
    · contradiction

theorem valid_elapse (v : Valid s) (n : Nat) : Valid (elapse s n) := by
  cases hp : s.pending with
  | none => simpa [elapse,hp] using v
  | some q =>
    simp only [elapse,hp]
    split
    · exact valid_restore v
    · rename_i before
      have ok := v.ticket _ hp
      refine ⟨v.core,v.data,?_⟩
      intro r hr
      cases hr
      exact ⟨⟨Nat.sub_pos_of_lt (Nat.lt_of_not_ge before),
        Nat.le_trans (Nat.sub_le _ _) ok.time.2⟩,ok.localLive,ok.compatible⟩

theorem valid_boot (v : Valid s) (b : Bool) : Valid (boot s b) := by
  cases hp : s.pending with
  | none =>
    simp only [boot,hp]
    exact ⟨Core.valid_restart,sync_tracks _ _,by simp⟩
  | some q =>
    simp only [boot,hp]
    split
    · rename_i keep
      refine ⟨Core.valid_restart,sync_tracks _ _,?_⟩
      intro p he
      cases he
      exact ⟨(v.ticket _ hp).time,by intro e; simp [e] at keep,by simp [Core.restart]⟩
    · exact ⟨Core.valid_restart,sync_tracks _ _,by simp⟩

theorem preservation (v : Valid s) (h : Step π s a r t) : Valid t := by
  cases a with
  | rpc i op f =>
    by_cases ok : r = .ok
    · subst r
      exact valid_rpc v h
    · rw [rpc_non_success h ok]
      exact v
  | hello b =>
    cases b <;> simp [Step,step] at h <;> rw [← h.1]
    · exact v
    · exact valid_connect v
  | lost i =>
    simp [Step,step] at h
    rw [← h.1]
    exact valid_terminate v
  | elapse n =>
    simp [Step,step] at h
    rw [← h.1]
    exact valid_elapse v n
  | reboot b =>
    simp [Step,step] at h
    rw [← h.1]
    exact valid_boot v b

theorem reachable_valid (h : Reach π s) : Valid s := by
  induction h with
  | initial => exact valid_initial
  | next _ st ih => exact preservation ih st

theorem mutual_exclusion (h : Reach π s) (a : i ∈ s.core.holders d)
    (b : j ∈ s.core.holders d) : i = j :=
  Core.exclusive (reachable_valid h).core a b

theorem no_orphan_lock (h : Reach π s) (a : i ∈ s.core.holders d) :
    i ∈ s.core.live := Core.owner_live (reachable_valid h).core a

theorem clean_consistency (h : Reach π s) (clean : s.db.dirty = false)
    (free : s.core.candLocks = []) : s.db.candidate = s.db.running :=
  (reachable_valid h).data clean free

theorem pending_invariant (h : Reach π s) (hp : s.pending = some p) :
    PendingOK s.core p := (reachable_valid h).ticket p hp

end Netconf
