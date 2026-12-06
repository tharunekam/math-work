import BisectorCounting
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace Erdos132.BisectorReflections
open Finset AffineSubspace EuclideanGeometry
open Erdos132.BisectorCounting (centers shared equidistant)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def mirror (a b : Plane) : Plane ≃ᵃⁱ[ℝ] Plane := by
  letI : Nonempty (perpBisector a b) := ⟨⟨_,midpoint_mem_perpBisector a b⟩⟩
  exact reflection (perpBisector a b)

/-- The orthogonal affine reflection in the perpendicular bisector exchanges
the endpoints and fixes exactly their equidistant locus. -/
theorem mirror_action (a b : Plane) :
    mirror a b a=b ∧ mirror a b b=a ∧ ∀ x, mirror a b x=x ↔ dist x a=dist x b := by
  let S := perpBisector a b
  let M := midpoint ℝ a b
  have hm : M ∈ S := midpoint_mem_perpBisector a b
  letI : Nonempty S := ⟨⟨M,hm⟩⟩
  have orth : b -ᵥ a ∈ S.directionᗮ := by
    rw [show S.direction=(ℝ ∙ (b -ᵥ a))ᗮ from direction_perpBisector _ _,
      Submodule.orthogonal_orthogonal]
    exact Submodule.subset_span (Set.mem_singleton _)
  have va : a -ᵥ M ∈ S.directionᗮ := by
    change a -ᵥ midpoint ℝ a b ∈ _
    rw [left_vsub_midpoint,←neg_vsub_eq_vsub_rev b a]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ orth)
  have opposite : -(a -ᵥ M) = b -ᵥ M := by
    dsimp [M]
    rw [left_vsub_midpoint,right_vsub_midpoint,←smul_neg,neg_vsub_eq_vsub_rev]
  have first : reflection S a=b := by
    have h := reflection_orthogonal_vadd hm va
    simpa only [opposite,vsub_vadd] using h
  have second : reflection S b=a := by
    simpa only [first] using reflection_reflection S a
  refine ⟨first,second,?_⟩
  intro x
  exact (reflection_eq_self_iff (s:=S) x).trans mem_perpBisector_iff_dist_eq

theorem centers_collinear {A P : Finset Plane} (hp : P ∈ A.powersetCard 2) :
    Collinear ℝ (centers dist A P : Set Plane) := by
  obtain ⟨_,card⟩ := mem_powersetCard.mp hp
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp card
  let S := perpBisector a b
  have nonempty : (S : Set Plane).Nonempty := perpBisector_nonempty
  have proper : S.direction ≠ ⊤ := by
    intro top
    have hh := (direction_eq_top_iff_of_nonempty nonempty).mp top
    exact ab (perpBisector_eq_top.mp hh)
  have rank := Submodule.finrank_lt proper
  rw [finrank_euclideanSpace_fin] at rank
  have col : Collinear ℝ (S : Set Plane) := by
    apply collinear_iff_finrank_le_one.mpr
    rw [←direction_affineSpan,affineSpan_coe]
    omega
  apply Collinear.subset _ col
  intro x hx
  exact mem_perpBisector_iff_dist_eq.mpr ((mem_filter.mp hx).2 a (by simp) b (by simp))

/-- Each pair counted in the shared-bisector bound yields two distinct fixed
sites of the same affine reflection. Different pairs can share their axis. -/
theorem two_fixed {A P : Finset Plane} (hp : P ∈ shared dist A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ P={a,b} ∧ mirror a b a=b ∧ mirror a b b=a ∧
      ∃ u ∈ A, ∃ v ∈ A, u≠v ∧ mirror a b u=u ∧ mirror a b v=v := by
  obtain ⟨hP,many⟩ := mem_filter.mp hp
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hP
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp card
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp many
  obtain ⟨ua,ud⟩ := mem_filter.mp hu
  obtain ⟨va,vd⟩ := mem_filter.mp hv
  obtain ⟨swap,back,fixpoint⟩ := mirror_action a b
  exact ⟨a,sub (by simp),b,sub (by simp),ab,rfl,swap,back,
    u,ua,v,va,ne,(fixpoint u).mpr (ud a (by simp) b (by simp)),
    (fixpoint v).mpr (vd a (by simp) b (by simp))⟩

end Erdos132.BisectorReflections
#print axioms Erdos132.BisectorReflections.mirror_action
#print axioms Erdos132.BisectorReflections.centers_collinear
#print axioms Erdos132.BisectorReflections.two_fixed
