import TrueWeightedBohrDictionary

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting

namespace E138Regularity.PhysicalProbeSampling

/-- The unfiltered observable and the exact Freiman subweight differ at every
frequency by at most their actual omitted mean. -/
theorem observed_fourier_loss {G : Type*} [Fintype G] [AddCommGroup G]
    (m y : G → ℝ) (below : ∀ z, y z ≤ m z) (χ : AddChar G ℂ) :
    ‖fourierCoeff (fun z => (y z:ℂ)) χ-fourierCoeff (fun z => (m z:ℂ)) χ‖ ≤
      𝔼 z, (m z-y z) := by
  unfold OMA.AP4Counting.fourierCoeff
  rw [←expect_sub_distrib]
  calc
    _ ≤ 𝔼 z, ‖conj (χ z)*(y z:ℂ)-conj (χ z)*(m z:ℂ)‖ := complex_norm_expect_le _
    _ = _ := by
      apply expect_congr rfl
      intro z _
      rw [←mul_sub,←Complex.ofReal_sub,norm_mul,Complex.norm_conj,χ.norm_apply,one_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (below z))]
      ring

/-- The complete generating character set remains visible in the genuine
observable row before the direction-specific Freiman graph has been chosen. -/
theorem original_bohr_generators_remain_observable {G : Type*} [Fintype G] [AddCommGroup G]
    (m y : G → ℝ) (below : ∀ z, y z ≤ m z) {a : ℝ} (ap : 0 < a) (a1 : a ≤ 1)
    (tiny : (𝔼 z, (m z-y z)) ≤ a^2/32) (χ : AddChar G ℂ)
    (selected : χ ∈ originalHeavyChars y a) :
    a^2/32 ≤ ‖fourierCoeff (fun z => (m z:ℂ)) χ‖ := by
  let u := fourierCoeff (fun z => (y z:ℂ)) χ
  let v := fourierCoeff (fun z => (m z:ℂ)) χ
  have h : a^3/256 ≤ ‖u‖^2 := by
    have sq := (mem_filter.mp selected).2
    simpa only [originalSpectrum,Complex.normSq_eq_norm_sq,u] using sq
  have power : a^4 ≤ a^3 := by
    simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left a1 (pow_nonneg ap.le 3)
  have compare : (a^2/16)^2 ≤ ‖u‖^2 := by nlinarith only [power,h]
  have lower : a^2/16 ≤ ‖u‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp compare
  have distance : ‖u-v‖ ≤ a^2/32 := (observed_fourier_loss m y below χ).trans tiny
  have tri := norm_add_le (u-v) v
  rw [sub_add_cancel] at tri
  change a^2/32 ≤ ‖v‖
  linarith

end E138Regularity.PhysicalProbeSampling
