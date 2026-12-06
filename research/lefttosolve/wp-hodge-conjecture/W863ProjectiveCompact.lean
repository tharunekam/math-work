import W863SegreClosed
import W863SmoothChartLift
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Compactness of any algebraic set in the registered projective matrix model.
Intersect the homogeneous affine cone with the unit sphere of the finite
complex coordinate space. Normalization does not change a projector or the
zero locus of a homogeneous polynomial, including in degree zero. -/

namespace W863ProjectiveCompact

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open Set Metric
open scoped ContDiff

variable {n : ℕ}

def zeroLocus (S : Set (MvPolynomial (Fin (n+1)) ℂ)) : Set (Fin (n+1) → ℂ) :=
  {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}

theorem closed_zeroLocus (S : Set (MvPolynomial (Fin (n+1)) ℂ)) : IsClosed (zeroLocus S) := by
  have e : zeroLocus S = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
    ext z
    simp [zeroLocus]
  rw [e]
  exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const

theorem unit_image {X : Set (HSpace n)} (S : Set (MvPolynomial (Fin (n+1)) ℂ))
    (hom : ∀ p ∈ S, ∃ d : ℕ, p.IsHomogeneous d)
    (describes : ∀ x, x ∈ X ↔ ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ p ∈ S, MvPolynomial.eval z p = 0) :
    projPt '' (sphere 0 1 ∩ zeroLocus S) = X := by
  ext x
  constructor
  · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
    have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
    exact (describes _).mpr ⟨z, fun he => by simpa [he] using norm_one, rfl, hz⟩
  · intro hx
    obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
    let a : ℂ := (‖z‖ : ℂ)⁻¹
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
    have normalized : ‖a • z‖ = 1 := by
      rw [norm_smul]
      simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        inv_mul_cancel₀ hz']
    have hnz : a • z ≠ 0 := smul_ne_zero ha hz
    refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
    · simpa only [mem_sphere, dist_zero_right] using normalized
    · intro p hp
      obtain ⟨d, hd⟩ := hom p hp
      rw [W863SegreClosed.eval_smul hd, hzero p hp, mul_zero]
    · exact ((projPt_eq_iff hnz hz).mpr ⟨a, ha, fun _ => rfl⟩).trans hproj

theorem projAlg_compact {X : Set (HSpace n)} (h : ProjAlg n X) : IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  rw [← unit_image S hom describes]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right (closed_zeroLocus S)).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simpa [he] using norm_one
  exact (W863SmoothChartLift.contDiffAt_projPt nz 1).continuousAt.continuousWithinAt

theorem smoothProj_compact {d : ℕ} {X : Set (HSpace n)} (h : SmoothProj n d X) : IsCompact X :=
  projAlg_compact h.1

theorem projAlg_closed {X : Set (HSpace n)} (h : ProjAlg n X) : IsClosed X :=
  (projAlg_compact h).isClosed

end W863ProjectiveCompact
