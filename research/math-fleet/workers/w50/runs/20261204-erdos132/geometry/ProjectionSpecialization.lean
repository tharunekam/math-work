import Mathlib

namespace Erdos132.ProjectionSpecialization

open Finset

/-- One rational linear functional separates zero from a prescribed finite
family of nonzero real values; the ambient rational dimension can be infinite. -/
theorem finite_dual (S : Finset ℝ) (nz : ∀ x ∈ S, x ≠ 0) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ S, f x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨f,hf⟩ := ih (fun y hy => nz y (mem_insert_of_mem hy))
    have hxb : x ∉ (⊥ : Submodule ℚ ℝ) := by simpa using nz x (mem_insert_self x S)
    obtain ⟨g,hg,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxb inferInstance
    let bad := (insert x S).image (fun y => -(f y)/(g y))
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨f+t • g, ?_⟩
    intro y hy hzero
    change f y+t*g y=0 at hzero
    by_cases hgy : g y=0
    · have hfy : f y=0 := by simpa [hgy] using hzero
      rcases mem_insert.mp hy with he | hmem
      · subst y
        exact hg hgy
      · exact hf y hmem hfy
    · apply ht
      apply mem_image.mpr
      refine ⟨y,hy,?_⟩
      apply (div_eq_iff hgy).mpr
      linarith only [hzero]

/-- A single rational linear map is injective on an arbitrary finite real
coordinate set. All signed differences are preserved additively. -/
theorem finite_coordinates (S : Finset ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, Set.InjOn f (S : Set ℝ) := by
  classical
  let gaps := S.offDiag.image (fun p => p.1-p.2)
  have nz : ∀ x ∈ gaps, x ≠ 0 := by
    intro x hx
    obtain ⟨⟨y,z⟩,hp,rfl⟩ := mem_image.mp hx
    exact sub_ne_zero.mpr (mem_offDiag.mp hp).2.2
  obtain ⟨f,hf⟩ := finite_dual gaps nz
  refine ⟨f, ?_⟩
  intro x hx y hy eq
  by_contra ne
  have gap : x-y ∈ gaps := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  exact hf (x-y) gap (by rw [map_sub,eq,sub_self])

/-- Equality of squared real displacement survives an arbitrary additive
rational projection when the two displacements differ only by sign. -/
theorem projected_square (f : ℝ →ₗ[ℚ] ℚ) {x y u v : ℝ}
    (h : (x-y)^2=(u-v)^2) : (f x-f y)^2=(f u-f v)^2 := by
  have zero : ((x-y)-(u-v))*((x-y)+(u-v))=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp zero with hsame | hopp
  · have eq := congrArg f (sub_eq_zero.mp hsame)
    simp only [map_sub] at eq
    rw [eq]
  · have eq := congrArg f (show x-y= -(u-v) by linarith only [hopp])
    simp only [map_sub,map_neg] at eq
    rw [eq]
    ring

#print axioms finite_dual
#print axioms finite_coordinates
#print axioms projected_square
end Erdos132.ProjectionSpecialization
