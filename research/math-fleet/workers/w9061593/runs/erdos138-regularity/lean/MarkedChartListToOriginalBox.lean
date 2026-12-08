import OriginalModelCellSelection
import SignalToPhysicalEndpointBox

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization OMA.OriginalChartCover
open scoped BigOperators

/-- The multiaffine list may change between cells and between marked
sites. A quantitative cover of the genuine frequency selector gives
one physical common-step box, with its endpoint polynomials fixed
before taking the average over any spatial translate. -/
theorem marked_chart_list_to_original_box {p n N : ℕ} [Fact p.Prime] [NeZero N]
    {I : Type*} [Fintype I] [Nonempty I] (large : n+1 < p)
    (L : I → ℕ) (side : ∀ i, 0 < L i)
    (b : I → Fin n → ZMod p) (q : I → ZMod p)
    (c : I → Fin N → Finset (Fin n) → ZMod p)
    (ξ : (Fin n → ZMod p) → ZMod p) (f : ZMod p → ℝ) (χ : AddChar (ZMod p) ℂ)
    (marked : (i : I) → Finset (Fin n → Fin (L i))) {β μ : ℝ}
    (trueSignal : ∀ i j, j ∈ marked i →
      let h (k : Fin n) := b i k + q i*((j k).val : ZMod p)
      β ≤ Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (ξ h) χ h x))
    (modeled : ∀ i j, j ∈ marked i →
      let h (k : Fin n) := b i k + q i*((j k).val : ZMod p)
      ∃ a : Fin N, physicalFrequency (c i a) h = ξ h)
    (density : μ*(∑ i, (Fintype.card (Fin n → Fin (L i)) : ℝ)) ≤
      β*(∑ i, ((marked i).card : ℝ))) :
    ∃ i : I, ∃ a : Fin N,
      (μ/(N : ℝ) ≤ 𝔼 j : Fin n → Fin (L i),
        let h (k : Fin n) := b i k + q i*((j k).val : ZMod p)
        Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency (c i a) h) χ h x)) ∧
      ∃ P : Finset (Option (Fin n)) → (ZMod p)[X],
        (∀ U, (P U).natDegree ≤ n+1) ∧ μ/(N : ℝ) ≤ (4:ℝ)^n *
          (𝔼 t : ZMod p, endpointBoxAverage
            (localizedTwist P f χ (q i) t (b i) (fun j : Fin (2*L i) => (j.val : ZMod p)))).re := by
  classical
  letI (i : I) : NeZero (L i) := ⟨(side i).ne'⟩
  let h (i : I) (j : Fin n → Fin (L i)) (k : Fin n) :=
    b i k + q i*((j k).val : ZMod p)
  let score (i : I) (a : Fin N) (j : Fin n → Fin (L i)) :=
    Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency (c i a) (h i j)) χ (h i j) x)
  have cover (i : I) (j : Fin n → Fin (L i)) (hj : j ∈ marked i) :
      ∃ a, β ≤ score i a j := by
    obtain ⟨a, same⟩ := modeled i j hj
    change physicalFrequency (c i a) (h i j) = ξ (h i j) at same
    refine ⟨a, ?_⟩
    dsimp only [score]
    rw [same]
    exact trueSignal i j hj
  obtain ⟨i, a, card, mass⟩ := choose_original_model_cell marked score
    (fun _ _ _ => Complex.normSq_nonneg _) cover density
  have normal : μ / (N : ℝ) ≤ 𝔼 j, score i a j := by
    rw [Fintype.expect_eq_sum_div_card]
    exact (le_div_iff₀ (by exact_mod_cast card)).mpr mass
  exact ⟨i, a, normal, signal_to_physical_box large (side i) (c i a) f χ (b i) (q i) normal⟩

end E138Regularity.Higher
