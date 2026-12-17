import Netconf.Basic

namespace Netconf.Core

def Sound (xs live : List Sid) : Prop :=
  xs = [] ∨ ∃ i ∈ live, xs = [i]

structure Valid (c : Core) : Prop where
  ids : ∀ i ∈ c.live, 0 < i ∧ i ≤ c.high
  unique : c.live.Nodup
  running : Sound c.runLocks c.live
  candidate : Sound c.candLocks c.live

variable {c : Core} {i j : Sid} {d : Store}

theorem empty_valid : Valid {} := by
  constructor <;> simp [Sound]

theorem valid_connect (v : Valid c) : Valid c.connect := by
  have fresh : c.high + 1 ∉ c.live := by
    intro h
    exact Nat.not_succ_le_self _ (v.ids _ h).2
  have lift (xs : List Sid) (h : Sound xs c.live) : Sound xs c.connect.live := by
    rcases h with h | ⟨j,h,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j,List.mem_cons_of_mem _ h,rfl⟩
  constructor
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · simp [connect]
    · exact ⟨(v.ids _ hk).1, Nat.le_succ_of_le (v.ids _ hk).2⟩
  · exact List.nodup_cons.mpr ⟨fresh,v.unique⟩
  · exact lift _ v.running
  · exact lift _ v.candidate

theorem valid_grant (v : Valid c) (online : i ∈ c.live) (free : c.holders d = []) :
    Valid (c.grant i d) := by
  cases d with
  | running =>
    exact ⟨v.ids,v.unique,Or.inr ⟨i,online,congrArg (i :: ·) free⟩,v.candidate⟩
  | candidate =>
    exact ⟨v.ids,v.unique,v.running,Or.inr ⟨i,online,congrArg (i :: ·) free⟩⟩

theorem filter_sound {xs ys : List Sid} (h : Sound xs ys) (k : Sid) :
    Sound (xs.filter (· != k)) ys ∧
    Sound (xs.filter (· != k)) (ys.filter (· != k)) := by
  rcases h with rfl | ⟨j,hj,rfl⟩
  · simp [Sound]
  · by_cases e : j = k <;> simp [Sound,e,hj]

theorem valid_release (v : Valid c) : Valid (c.release i d) := by
  cases d
  · exact ⟨v.ids,v.unique,(filter_sound v.running _).1,v.candidate⟩
  · exact ⟨v.ids,v.unique,v.running,(filter_sound v.candidate _).1⟩

theorem valid_disconnect (v : Valid c) : Valid (c.disconnect i) :=
  ⟨fun k h => v.ids k (List.mem_filter.mp h).1,
   v.unique.filter _, (filter_sound v.running _).2, (filter_sound v.candidate _).2⟩

theorem valid_restart : Valid c.restart := by
  constructor <;> simp [restart,Sound]

theorem sound_store (v : Valid c) (target : Store) : Sound (c.holders target) c.live := by
  cases target
  · exact v.running
  · exact v.candidate

theorem owner_live (v : Valid c) (hi : i ∈ c.holders d) : i ∈ c.live := by
  rcases sound_store v d with h | ⟨k,hk,h⟩
  · simp [h] at hi
  · simp [h] at hi
    exact hi ▸ hk

theorem exclusive (v : Valid c) (hi : i ∈ c.holders d) (hj : j ∈ c.holders d) :
    i = j := by
  rcases sound_store v d with h | ⟨k,_,h⟩
  · simp [h] at hi
  · simp [h] at hi hj
    exact hi.trans hj.symm

@[simp] theorem disconnect_holds :
    j ∈ (c.disconnect i).holders d ↔ j ∈ c.holders d ∧ j ≠ i := by
  cases d <;> simp [disconnect,release,holders]

@[simp] theorem disconnect_live :
    j ∈ (c.disconnect i).live ↔ j ∈ c.live ∧ j ≠ i := by
  simp [disconnect,release]

end Netconf.Core
