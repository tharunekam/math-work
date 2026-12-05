import AntipodalVertex

namespace Erdos132.AntipodalHull

open Finset
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A large convex subset of a symmetric set cannot contain the center if
its complement has at most two sites. If it contained the center, the
reflections of all its other sites would inject into that complement. -/
theorem center_outside (A C : Finset E) (o : E)
    (symm : ∀ z ∈ A, AffineEquiv.pointReflection ℝ o z ∈ A)
    (inside : C ⊆ A) (position : InConvexPosition C)
    (large : 6 ≤ A.card) (near : A.card ≤ C.card+2) : o ∉ C := by
  classical
  intro oc
  let r := AffineEquiv.pointReflection ℝ o
  have fixed : r o = o := AffineEquiv.pointReflection_self ℝ o
  have image : (C.erase o).map r.toEquiv.toEmbedding ⊆ A \ C := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    obtain ⟨vo,vc⟩ := mem_erase.mp hv
    refine mem_sdiff.mpr ⟨symm _ (inside vc),?_⟩
    intro rc
    apply position o oc
    have ro : r v ≠ o := fun eq => vo (r.injective (eq.trans fixed.symm))
    exact (convex_convexHull ℝ (↑(C.erase o) : Set E)).mem_of_wbtw (wbtw_pointReflection ℝ o v)
      (subset_convexHull ℝ _ (mem_erase.mpr ⟨vo,vc⟩ : v ∈ C.erase o))
      (subset_convexHull ℝ _ (mem_erase.mpr ⟨ro,rc⟩ : r v ∈ C.erase o))
  have count := card_le_card image
  rw [card_map,card_erase_of_mem oc,card_sdiff_of_subset inside] at count
  omega

/-- At most two deletions suffice to obtain convex position exactly when the
noncentral sites themselves are in convex position, in the direction needed
for centrally symmetric configurations containing their center. -/
theorem erase_center_convex (A C : Finset E) (o : E)
    (symm : ∀ z ∈ A, AffineEquiv.pointReflection ℝ o z ∈ A) (oa : o ∈ A)
    (inside : C ⊆ A) (position : InConvexPosition C)
    (large : 6 ≤ A.card) (near : A.card ≤ C.card+2) :
    InConvexPosition (A.erase o) := by
  classical
  let B := A.erase o
  suffices hB : InConvexPosition B by
    refine (congrArg InConvexPosition ?_).mp hB
    exact Finset.ext (fun x => by simp only [B,mem_erase])
  let r := AffineEquiv.pointReflection ℝ o
  have fixed : r o = o := AffineEquiv.pointReflection_self ℝ o
  have absent := center_outside A C o symm inside position large near
  have cb : C ⊆ B := fun x hx => mem_erase.mpr ⟨fun eq => absent (eq ▸ hx),inside hx⟩
  have bc : B.card = A.card-1 := card_erase_of_mem oa
  by_cases enough : B.card ≤ C.card
  · have eq := eq_of_subset_of_card_le cb enough
    exact (congrArg InConvexPosition eq).mp position
  obtain ⟨w,wb,wc⟩ := exists_mem_notMem_of_card_lt_card (lt_of_not_ge enough)
  have ce : C ⊆ B.erase w := fun x hx => mem_erase.mpr ⟨fun eq => wc (eq ▸ hx),cb hx⟩
  have eq : C = B.erase w := eq_of_subset_of_card_le ce (by rw [card_erase_of_mem wb]; omega)
  have wb0 := (mem_erase.mp wb).1
  have distinct : w ≠ r w := fun e =>
    wb0 ((AffineEquiv.pointReflection_fixed_iff_of_module (k := ℝ)).mp e.symm)
  refine recover_erased_vertex B o w ?_ (by omega) wb distinct ((congrArg InConvexPosition eq).mp position)
  intro x hx
  obtain ⟨xo,xa⟩ := mem_erase.mp hx
  exact mem_erase.mpr ⟨fun e => xo (r.injective (e.trans fixed.symm)),symm x xa⟩

end Erdos132.AntipodalHull

#print axioms Erdos132.AntipodalHull.center_outside
#print axioms Erdos132.AntipodalHull.erase_center_convex
