import FleetHelpers.BlowupCount
import FleetHelpers.MissingDensity

/-! The fourteen affine planes on eight points give the exact ordinary
four-uniform extremal count for a forbidden five-clique. -/

namespace FleetHelpers.QuarticEight

open Finset FleetHelpers.Erdos712

def planes : Finset (Finset (Fin 8)) :=
  {{0,1,2,3},
    {0,1,4,5},
    {0,1,6,7},
    {0,2,4,6},
    {0,2,5,7},
    {0,3,4,7},
    {0,3,5,6},
    {1,2,4,7},
    {1,2,5,6},
    {1,3,4,6},
    {1,3,5,7},
    {2,3,4,5},
    {2,3,6,7},
    {4,5,6,7}}

def graph : Finset (Finset (Fin 8)) := univ.powersetCard 4 \ planes

theorem count : graph.card=56 := by decide +kernel

theorem blocks_five : ∀ S ∈ (univ : Finset (Fin 8)).powersetCard 5,
    ∃ e ∈ S.powersetCard 4, e∉graph := by decide +kernel

theorem extremal : Hypergraph.cliqueExtremalNumber 8 4 5 = 56 := by
  classical
  apply Nat.le_antisymm
  · have h5 := FleetHelpers.cliqueExtremalNumber_le_choose_sub_one
      (n := 5) (r := 4) (k := 5) le_rfl
    norm_num [Nat.choose] at h5
    have bound : (Hypergraph.cliqueExtremalNumber 5 4 5 : ℝ) ≤ 4 := by exact_mod_cast h5
    have ratios : edgeDensity 8 5 4 ≤ edgeDensity 5 5 4 :=
      (edgeDensity_succ_le (n := 7) (r := 4) (k := 5) (by decide)).trans
        ((edgeDensity_succ_le (n := 6) (by decide)).trans
          (edgeDensity_succ_le (n := 5) (by decide)))
    unfold edgeDensity at ratios
    norm_num [Nat.choose] at ratios
    have upper : (Hypergraph.cliqueExtremalNumber 8 4 5 : ℝ) ≤ 56 := by linarith only [ratios,bound]
    exact_mod_cast upper
  · have hu : graph.IsUniform 4 := fun e h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2
    have hf : ¬graph.ContainsCompleteHypergraph 4 5 := by
      rintro ⟨S,sz,covers⟩
      obtain ⟨e,inside,absent⟩ := blocks_five S (mem_powersetCard.mpr ⟨subset_univ _,sz⟩)
      exact absent (covers inside)
    simpa [count] using FleetHelpers.Blowup.card_le_extremal_of_equiv (Equiv.refl (Fin 8)) graph hu hf

end FleetHelpers.QuarticEight
