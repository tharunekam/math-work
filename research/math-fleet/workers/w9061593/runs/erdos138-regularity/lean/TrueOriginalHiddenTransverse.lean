import OriginalNetworkFactorization
import OriginalHiddenSpectrum

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark E138Regularity.OriginalWeightedNeighborhood

namespace E138Regularity.PhysicalProbeSampling

theorem actual_pair_sums_are_physical_averages {Z V : Type*} [Fintype Z] [AddCommGroup Z]
    [Fintype V] [AddCommGroup V] (μ : Z × V → ℝ) (z : Z) (v : V) :
    (normalizedPairSums (Fintype.card Z:ℝ) μ (z,v):ℂ)=
      𝔼 y : Z, ∑ l : V, (μ (y,l):ℂ)*(μ (z-y,v-l):ℂ) := by
  classical
  rw [normalizedPairSums,Fintype.sum_prod_type,Fintype.expect_eq_sum_div_card]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_mul]

theorem integrated_half_is_true_filtered_row {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type*} [Fintype I]
    (μ : ZMod p × (I → ZMod q) → ℝ) (u : Fin 4096 → ZMod p) (w : Fin 4096 → (I → ZMod q))
    (a : I → ZMod q) (b : ZMod q) (z : ZMod p) (L : ℕ) :
    integratedOriginalHalf (fun x => (μ x:ℂ)) u z w (markProbeEval a) b (scalarWindow q L)=
      (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ) := by
  classical
  simp only [integratedOriginalHalf,originalFilteredPhysicalRow,physicalMarkMarginal,
    observedOriginalWeight,tupleHit,zipProbe,Prod.mk_add_mk,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_prod,actual_pair_sums_are_physical_averages,mul_assoc]

/-- The two-sided 20484-rectangle network is exactly the hidden-label
physical observable from which every genuine local chart generator was selected. -/
theorem expanded_probe_is_original_hidden_spectrum {G I : Type*} {m p q : ℕ} [Fintype G] [AddCommGroup G]
    [Fintype I] [Fact p.Prime] [Fact q.Prime] (A : Finset ((Fin m → G) × ZMod p))
    (F : (Fin m → G) → ZMod p → (I → ZMod q)) (h : Fin m → G) (u : Fin 4096 → ZMod p)
    (a : I → ZMod q) (b : ZMod q) (L : ℕ) (t : ZMod p) :
    expandedOriginalProbe A F h u (markProbeEval a) b (scalarWindow q L) t=
      originalHiddenSpectrum (originalMarkWeight A F h) u a b L t := by
  classical
  let μ := originalMarkWeight A F h
  unfold expandedOriginalProbe
  simp_rw [integrated_original_probe_factorization]
  rw [expect_sum_comm]
  unfold originalHiddenSpectrum
  apply sum_congr rfl
  intro w _
  rw [←mul_expect,complexCorrelation]
  simp only [Complex.ofReal_prod]
  apply congrArg (fun s : ℂ => (∏ j, (μ (u j,w j):ℂ))*s)
  apply expect_congr rfl
  intro z _
  simp only [Fintype.prod_bool,Bool.false_eq_true,if_false,if_true,
    integrated_half_is_true_filtered_row,Complex.conj_ofReal,mul_comm]

/-- The original observable has transverse Fourier algebra norm at most one
along every physical axis, independent of the number of output coordinates. -/
theorem true_original_hidden_spectrum_transverse {G I : Type*} {m p q : ℕ} [Fintype G] [AddCommGroup G]
    [Fintype I] [Fact p.Prime] [Fact q.Prime] (A : Finset ((Fin m → G) × ZMod p))
    (F : (Fin m → G) → ZMod p → (I → ZMod q)) (h : Fin m → G) (i : Fin m)
    (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (L : ℕ)
    (hit : (scalarWindow q L).Nonempty) (t : ZMod p) :
    physicalFourierAlgebra (fun e => originalHiddenSpectrum (originalMarkWeight A F (Function.update h i e)) u a b L t) ≤ 1 := by
  simp_rw [←expanded_probe_is_original_hidden_spectrum]
  exact expanded_original_probe_transverse_bound A F h i u (markProbeEval a) b (scalarWindow q L) hit t

end E138Regularity.PhysicalProbeSampling
