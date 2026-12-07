import CubicInverseCore

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate

noncomputable def rawSliceWeight {G U:Type*} [AddCommGroup G] [Fintype G] [Fintype U]
    (f:U→G→ℂ) (χ:AddChar G ℂ) : ℝ :=
  𝔼 u:U,Complex.normSq (fourierCoeff (f u) χ)

/-- Holding the other physical sidelengths fixed leaves an average of genuine
autocorrelations. Its spectrum in the remaining sidelength is nonnegative. -/
theorem raw_slice_positive_sidelength_expansion {G U:Type*} [AddCommGroup G]
    [Fintype G] [Fintype U] (f:U→G→ℂ) (d:G) :
    (𝔼 u:U,complexCorrelation (f u) d)=
      ∑ χ:AddChar G ℂ,(rawSliceWeight f χ:ℂ)*χ d := by
  have coeff (χ:AddChar G ℂ) :
      fourierCoeff (fun h=>𝔼 u:U,complexCorrelation (f u) h) χ=(rawSliceWeight f χ:ℂ) := by
    rw [fourierCoeff_expect]
    simp only [fourierCoeff_correlation_normSq,rawSliceWeight,Complex.ofReal_expect]
  have eq:=fourier_expansion (fun h=>𝔼 u:U,complexCorrelation (f u) h) d
  simpa only [coeff] using eq.symm

theorem raw_slice_weights_subprobability {G U:Type*} [AddCommGroup G] [Fintype G]
    [Fintype U] [Nonempty U] (f:U→G→ℂ) (bound:∀ u x,‖f u x‖≤1) :
    (∀ χ,0≤rawSliceWeight f χ) ∧ (∑ χ,rawSliceWeight f χ)≤1 := by
  refine ⟨fun _=>Finset.expect_nonneg (fun _ _=>Complex.normSq_nonneg _),?_⟩
  calc
    _ = 𝔼 u:U,∑ χ:AddChar G ℂ,Complex.normSq (fourierCoeff (f u) χ) := by
      simp only [rawSliceWeight,Finset.expect_sum_comm]
    _ ≤ 𝔼 _u:U,(1:ℝ) := Finset.expect_le_expect (s:=univ) (fun u _=>fourier_mass_le_one _ (bound u))
    _ = 1 := Fintype.expect_const _

/-- Hölder converts a subprobability mixture of the graph's Fourier amplitudes
to its complete unweighted fourth moment at every transverse frequency. -/
theorem subprobability_fourth_moment {I K:Type*} [Fintype I] [Nonempty I]
    [Fintype K] [Nonempty K] (w a:I→K→ℝ) (nw:∀ i k,0≤w i k)
    (na:∀ i k,0≤a i k) (cap:∀ i,(∑ k,w i k)≤1) :
    (𝔼 i:I,∑ k,w i k*a i k)^4≤𝔼 i:I,∑ k,(a i k)^4 := by
  classical
  have mx (i:I) : ∃ k:K,∀ l:K,a i l≤a i k := by
    obtain ⟨k,_,hk⟩:=Finset.exists_max_image (Finset.univ:Finset K) (a i) Finset.univ_nonempty
    exact ⟨k,fun l=>hk l (Finset.mem_univ _)⟩
  choose k hk using mx
  have row (i:I) : (∑ l,w i l*a i l)≤a i (k i) := by
    calc
      _ ≤ ∑ l,w i l*a i (k i) := Finset.sum_le_sum (fun l _=>mul_le_mul_of_nonneg_left (hk i l) (nw i l))
      _ = (∑ l,w i l)*a i (k i) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1*a i (k i) := mul_le_mul_of_nonneg_right (cap i) (na i (k i))
      _ = _ := one_mul _
  calc
    _ ≤ (𝔼 i:I,a i (k i))^4 := pow_le_pow_left₀
      (Finset.expect_nonneg (fun i _=>Finset.sum_nonneg (fun l _=>mul_nonneg (nw i l) (na i l))))
      (Finset.expect_le_expect (s:=univ) (fun i _=>row i)) 4
    _ ≤ 𝔼 i:I,(a i (k i))^4 := even_power_expect_le _ 2
    _ ≤ _ := Finset.expect_le_expect (s:=univ) (fun i _=>
      Finset.single_le_sum (fun l _=>pow_nonneg (na i l) 4) (Finset.mem_univ (k i)))

end E138Regularity.Higher
