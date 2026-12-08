import OriginalNonaffineRowFourierMoment

open scoped BigOperators
open Finset Classical OMA.AP4Counting
namespace E138Regularity.PhysicalProbeSampling

/-- The full physical nontrivial spectrum has total squared magnitude δ(1−δ). -/
theorem nontrivial_original_row_mass {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    (∑ χ ∈ (univ : Finset (AddChar (ZMod p) ℂ)).erase 0,
      originalSpectrum (OMA.AP4Counting.indicator S) χ) = density S*(1-density S) := by
  classical
  let z := originalSpectrum (OMA.AP4Counting.indicator S)
  have total : (∑ χ, z χ)=density S := indicator_fourier_mass S
  have zero : z 0=(density S)^2 := original_spectrum_zero _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar (ZMod p) ℂ)), zero] at total
  change (∑ χ ∈ (univ : Finset (AddChar (ZMod p) ℂ)).erase 0, z χ)=_
  nlinarith only [total]

/-- The witness is a nonzero original physical character. Its Fourier
magnitude squared is z, so the bound gives magnitude at least order δ^(7/6). -/
theorem nonaffine_original_row_spectral_peak {p : ℕ} [Fact p.Prime] (hp : 5≤p)
    (S : Finset (ZMod p)) (hS : S.Nonempty) (g : ZMod p → ZMod p)
    (law : IsAddFreimanHom 6 (S : Set (ZMod p)) Set.univ g)
    (bad : ¬ ∃ a b : ZMod p, ∀ x∈S, g x=a*x+b) :
    ∃ χ : AddChar (ZMod p) ℂ, χ≠0 ∧ (density S)^8 ≤
      3*(originalSpectrum (OMA.AP4Counting.indicator S) χ)^3*(density S*(1-density S)) := by
  classical
  let T := (univ : Finset (AddChar (ZMod p) ℂ)).erase 0
  let z := originalSpectrum (OMA.AP4Counting.indicator S)
  have lower : (density S)^8 ≤ 3*∑ χ ∈ T, (z χ)^4 :=
    nonaffine_original_row_eighth hp S hS g law bad
  have pos : 0<(density S)^8 := pow_pos (density_pos_of_nonempty S hS) _
  have nonempty : T.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro empty
    rw [empty, Finset.sum_empty, mul_zero] at lower
    exact (not_lt_of_ge lower) pos
  obtain ⟨α, inT, biggest⟩ := Finset.exists_max_image T z nonempty
  have bound : (∑ χ∈T, (z χ)^4) ≤ (z α)^3 * ∑ χ∈T, z χ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ hχ
    have nn : 0≤z χ := Complex.normSq_nonneg _
    simpa only [← pow_succ] using
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn (biggest χ hχ) 3) nn)
  have total : (∑ χ∈T, z χ)=density S*(1-density S) := nontrivial_original_row_mass S
  rw [total] at bound
  refine ⟨α,(Finset.mem_erase.mp inT).1,?_⟩
  change (density S)^8 ≤ 3*(z α)^3*(density S*(1-density S))
  linarith only [lower,bound]

end E138Regularity.PhysicalProbeSampling
