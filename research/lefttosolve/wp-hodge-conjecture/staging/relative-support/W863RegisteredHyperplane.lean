import W863PowerAvoidance
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Staged exact hyperplane section in the registered projector model.
The homogeneous zero condition is independent of the choice of representative. -/
namespace W863RegisteredHyperplane

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1 W863PowerAvoidance
open scoped BigOperators

variable {n : ℕ}

def section (X : Set (HSpace n)) (c : Fin (n+1) → ℂ) : Set (HSpace n) :=
  {x | x ∈ X ∧ ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
    (∑ i, c i * z i) = 0}

theorem hyperplane_homogeneous (c : Fin (n+1) → ℂ) :
    (hyperplane c).IsHomogeneous 1 := by
  classical
  unfold hyperplane
  exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 1
    (fun i _ => MvPolynomial.isHomogeneous_C_mul_X (c i) i)

theorem section_mem_iff (X : Set (HSpace n)) (c z : Fin (n+1) → ℂ)
    (hz : z ≠ 0) :
    projPt z ∈ section X c ↔ projPt z ∈ X ∧ (∑ i, c i * z i) = 0 := by
  constructor
  · rintro ⟨hX,w,hw,he,hzero⟩
    obtain ⟨a,ha,hs⟩ := (projPt_eq_iff hz hw).mp he.symm
    have scale : (∑ i, c i * z i) = a * ∑ i, c i * w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hs i]
      ring
    exact ⟨hX, by rw [scale,hzero,mul_zero]⟩
  · rintro ⟨hX,hzero⟩
    exact ⟨hX,z,hz,rfl,hzero⟩

theorem projAlg_section {X : Set (HSpace n)} (hX : ProjAlg n X)
    (c : Fin (n+1) → ℂ) : ProjAlg n (section X c) := by
  classical
  obtain ⟨S,hom,desc⟩ := hX
  refine ⟨insert (hyperplane c) S, ?_, ?_⟩
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨1, hyperplane_homogeneous c⟩
    · exact hom p hp
  · intro x
    constructor
    · intro hx
      obtain ⟨z,hz,rfl,hS⟩ := (desc x).mp hx.1
      have hzero := ((section_mem_iff X c z hz).mp hx).2
      refine ⟨z,hz,rfl,?_⟩
      intro p hp
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact (eval_hyperplane c z).trans hzero
      · exact hS p hp
    · rintro ⟨z,hz,rfl,hS⟩
      have hmem : projPt z ∈ X :=
        (desc _).mpr ⟨z,hz,rfl,fun p hp => hS p (Set.mem_insert_of_mem _ hp)⟩
      have hzero : (∑ i, c i * z i) = 0 :=
        (eval_hyperplane c z).symm.trans (hS _ (Set.mem_insert _ _))
      exact (section_mem_iff X c z hz).mpr ⟨hmem,hzero⟩

end W863RegisteredHyperplane
