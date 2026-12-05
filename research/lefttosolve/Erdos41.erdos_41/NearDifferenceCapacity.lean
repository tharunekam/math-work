module
prelude
public import CubicWindowPacking
public import Init.Data.List.Pairwise
public import Init.Omega

@[expose] public section
namespace Erdos41.NearDifferenceCapacity
open CubicWindowPacking

/-- A common old prefix multiplies the exact cost of a collection of nearby
increasing outer pairs, even when the pairs come from many rank shells. -/
theorem near_pair_capacity (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (old : List Nat) (pairs : List (Nat × Nat)) (H : Nat)
    (oldDistinct : old.Nodup) (pairDistinct : pairs.Nodup)
    (oldSupport : ∀ x ∈ old, P x ∧ x ≤ H)
    (pairSupport : ∀ r ∈ pairs, P r.1 ∧ P r.2 ∧ r.1 < r.2 ∧ r.2 ≤ r.1+H)
    (separate : ∀ x ∈ old, ∀ r ∈ pairs, x < r.1) :
    old.length*pairs.length ≤ 2*H+1 := by
  let make (x : Nat) (r : Nat × Nat) : Row := ⟨x,r.1,r.2⟩
  let block (x : Nat) := pairs.map (make x)
  have distinctRows : (old.flatMap block).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ pairDistinct
      intro r s _ _ ne he
      apply ne
      obtain ⟨u,v⟩ := r
      obtain ⟨u',v'⟩ := s
      change Row.mk x u v = Row.mk x u' v' at he
      cases he
      rfl
    · apply List.Pairwise.imp_of_mem _ oldDistinct
      intro x y _ _ ne row hrow other hother he
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hrow
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hother
      exact ne (congrArg Row.x he)
  have validRows : ∀ row ∈ old.flatMap block, row.valid P := by
    intro row hrow
    obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp hrow
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    have ⟨hy,hz,hyz,_⟩ := pairSupport r hr
    exact ⟨(oldSupport _ hx).1,hy,hz,separate _ hx r hr,hyz⟩
  have bounds : ∀ row ∈ old.flatMap block,
      -(H : Int) ≤ row.signedValue ∧ row.signedValue ≤ H := by
    intro row hrow
    obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp hrow
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    have small := (oldSupport _ hx).2
    have ⟨_,_,order,gap⟩ := pairSupport r hr
    change -(H : Int) ≤ (x : Int)+r.1-r.2 ∧ (x : Int)+r.1-r.2 ≤ H
    omega
  have lengthBlocks (ps : List Nat) : (ps.flatMap block).length=ps.length*pairs.length := by
    induction ps with
    | nil => simp
    | cons x ps ih =>
      simp only [List.flatMap_cons, List.length_append, block, List.length_map,
        List.length_cons, Nat.succ_mul] at ih ⊢
      omega
  simpa only [lengthBlocks] using
    shared_capacity P uniq _ H distinctRows validRows bounds

end Erdos41.NearDifferenceCapacity
#print axioms Erdos41.NearDifferenceCapacity.near_pair_capacity
