module
prelude
public import Init.Data.List.Pairwise
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.ComparatorRankBoxes

private theorem constant_length {α β : Type} (xs : List α) (f : α → List β)
    (k : Nat) (h : ∀ x ∈ xs, (f x).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,head,tail,Nat.add_mul,Nat.one_mul]
    omega

private theorem separate {α β : Type} (xs : List α) (f : α → List β) (nd : xs.Nodup)
    (each : ∀ x ∈ xs, (f x).Nodup)
    (apart : ∀ x ∈ xs, ∀ y ∈ xs, x≠y → ∀ u ∈ f x, ∀ v ∈ f y, u≠v) :
    (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  exact ⟨each,nd.imp_of_mem (fun a b ne => apart _ a _ b ne)⟩

noncomputable def box {α : Type} (a b c : Nat) (make : Nat → Nat → Nat → α) : List α :=
  (List.range a).flatMap fun i => (List.range b).flatMap fun j =>
    (List.range c).map (make i j)

theorem length {α : Type} (a b c : Nat) (make : Nat → Nat → Nat → α) :
    (box a b c make).length=a*(b*c) := by
  unfold box
  rw [constant_length _ _ (b*c) (by
    intro i hi
    rw [constant_length _ _ c (fun j hj => by simp),List.length_range]),List.length_range]

theorem inside {α : Type} {a b c : Nat} {make : Nat → Nat → Nat → α}
    {x : α} (h : x∈box a b c make) :
    ∃ i<a, ∃ j<b, ∃ k<c, make i j k=x := by
  obtain ⟨i,hi,jhj⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,khk⟩ := List.mem_flatMap.mp jhj
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp khk
  exact ⟨i,List.mem_range.mp hi,j,List.mem_range.mp hj,k,List.mem_range.mp hk,eq⟩

theorem nodup {α : Type} (a b c : Nat) (make : Nat → Nat → Nat → α)
    (inj : ∀ i j k u v w, make i j k=make u v w → i=u ∧ j=v ∧ k=w) :
    (box a b c make).Nodup := by
  unfold box
  apply separate _ _ List.nodup_range
  · intro i hi
    apply separate _ _ List.nodup_range
    · intro j hj
      apply List.pairwise_map.mpr
      exact List.nodup_range.imp (fun ne eq => ne (inj i j _ i j _ eq).2.2)
    · intro j hj v hv ne x hx y hy eq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
      exact ne (inj i j k i v w eq).2.1
  · intro i hi u hu ne x hx y hy eq
    obtain ⟨j,hj,hk⟩ := List.mem_flatMap.mp hx
    obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp hy
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hw
    exact ne (inj i j k u v w eq).1

theorem union_nodup {α β : Type} (xs : List α) (f : α → List β) (nd : xs.Nodup)
    (each : ∀ x ∈ xs, (f x).Nodup)
    (apart : ∀ x ∈ xs, ∀ y ∈ xs, x≠y → ∀ u ∈ f x, ∀ v ∈ f y, u≠v) :
    (xs.flatMap f).Nodup := separate xs f nd each apart

end Erdos41.ComparatorRankBoxes
#print axioms Erdos41.ComparatorRankBoxes.length
#print axioms Erdos41.ComparatorRankBoxes.inside
#print axioms Erdos41.ComparatorRankBoxes.nodup

