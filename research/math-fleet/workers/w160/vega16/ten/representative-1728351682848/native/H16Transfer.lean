import TenCover
import H16Cover

namespace W160H16Transfer

theorem subgraph : ∀ x y : Fin 10, W160H16Meaning.rel x y → W160TenMeaning.rel x y := by
  decide +kernel

theorem ordered_energy_le (t : Fin 10 → ℝ) (nonneg : ∀ x, 0 ≤ t x) :
    W160Interpolation.edge W160H16Meaning.rel t t ≤
      W160Interpolation.edge W160TenMeaning.rel t t := by
  unfold W160Interpolation.edge
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases h : W160H16Meaning.rel x y
  · rw [if_pos h, if_pos (subgraph x y h)]
  · rw [if_neg h]
    by_cases hg : W160TenMeaning.rel x y
    · rw [if_pos hg]
      exact mul_nonneg (nonneg x) (nonneg y)
    · rw [if_neg hg]

theorem of_supergraph {weights : Array ℕ} (good : W160TenCover.Good weights) :
    W160H16Cover.Good weights := by
  intro w hw
  change W160Subdivision.Covers (W160TenMeaning.mass weights) w at hw
  obtain ⟨t, ht, hs, he⟩ := good w hw
  exact ⟨t, ht, hs, (ordered_energy_le t fun x => (ht x).1).trans he⟩

end W160H16Transfer
