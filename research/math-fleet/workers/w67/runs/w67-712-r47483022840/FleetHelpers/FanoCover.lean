import FleetHelpers.Schonheim

/-! An exact finite extremal number from the seven lines of the Fano plane. -/

namespace FleetHelpers.FanoCover

open Finset FleetHelpers.CoveringDuality

def lines : Family 7 :=
  {{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4,5}}

private theorem lines_uniform : lines.IsUniform 3 := by
  change ∀ B ∈ lines, B.card = 3
  decide +kernel
private theorem lines_count : lines.card = 7 := by decide +kernel
private theorem pairs_on_one_line :
    ∀ T ∈ (univ : Finset (Fin 7)).powersetCard 2,
      (lines.filter fun B => T ⊆ B).card = 1 := by decide +kernel

theorem lines_cover : Covers 2 lines := by
  intro T hT
  have h := pairs_on_one_line T (mem_powersetCard.mpr ⟨subset_univ _,hT⟩)
  have hn : 0 < (lines.filter fun B => T ⊆ B).card := by omega
  obtain ⟨B,hB⟩ := card_pos.mp hn
  exact ⟨B,(mem_filter.mp hB).1,(mem_filter.mp hB).2⟩

theorem extremal_seven_four_five : Hypergraph.cliqueExtremalNumber 7 4 5 = 28 := by
  have least := least_cover_size (by decide : 4 ≤ 5) (by decide : 5 ≤ 7)
  have min_le : (7 : ℕ).choose 4 - Hypergraph.cliqueExtremalNumber 7 4 5 ≤ 7 :=
    least.2 ⟨lines,lines_uniform,lines_cover,lines_count⟩
  have ub := FleetHelpers.Schonheim.extremal_le_choose_sub_lower
    (by decide : 4 ≤ 5) (by decide : 5 ≤ 7)
  have count : Nat.choose 7 4 = 35 := by decide
  have bound : FleetHelpers.Schonheim.lower (7-5) 7 (7-4) = 7 := by decide
  rw [count] at min_le
  rw [count,bound] at ub
  omega

end FleetHelpers.FanoCover
