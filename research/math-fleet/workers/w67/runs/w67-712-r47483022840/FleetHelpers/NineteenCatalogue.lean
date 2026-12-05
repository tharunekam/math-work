import FleetHelpers.NineteenLabels
import FleetHelpers.NineteenSeed00
import FleetHelpers.NineteenSeed01
import FleetHelpers.NineteenSeed02
import FleetHelpers.NineteenSeed03
import FleetHelpers.NineteenSeed04
import FleetHelpers.NineteenSeed05
import FleetHelpers.NineteenSeed06
import FleetHelpers.NineteenSeed07
import FleetHelpers.NineteenSeed08
import FleetHelpers.NineteenSeed09
import FleetHelpers.NineteenSeed10
import FleetHelpers.NineteenSeed11
import FleetHelpers.NineteenSeed12
import FleetHelpers.NineteenSeed13
import FleetHelpers.NineteenSeed14
import FleetHelpers.NineteenSeed15

namespace FleetHelpers.NineteenCatalogue

open FleetHelpers.NineteenLabels FleetHelpers.NineteenReduction

/-- The sixteen labeled 486-edge triple systems, in Markström's published order. -/
def seeds : List Nat :=
  [NineteenSeed00.old,
   NineteenSeed01.old,
   NineteenSeed02.old,
   NineteenSeed03.old,
   NineteenSeed04.old,
   NineteenSeed05.old,
   NineteenSeed06.old,
   NineteenSeed07.old,
   NineteenSeed08.old,
   NineteenSeed09.old,
   NineteenSeed10.old,
   NineteenSeed11.old,
   NineteenSeed12.old,
   NineteenSeed13.old,
   NineteenSeed14.old,
   NineteenSeed15.old]

theorem numeric {old : Nat} (h : old ∈ seeds) : NumericBlock old := by
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact NineteenSeed00.blocks
  · exact NineteenSeed01.blocks
  · exact NineteenSeed02.blocks
  · exact NineteenSeed03.blocks
  · exact NineteenSeed04.blocks
  · exact NineteenSeed05.blocks
  · exact NineteenSeed06.blocks
  · exact NineteenSeed07.blocks
  · exact NineteenSeed08.blocks
  · exact NineteenSeed09.blocks
  · exact NineteenSeed10.blocks
  · exact NineteenSeed11.blocks
  · exact NineteenSeed12.blocks
  · exact NineteenSeed13.blocks
  · exact NineteenSeed14.blocks
  · exact NineteenSeed15.blocks

/-- The numerical premises are the published order-17 and order-18 upper
bounds. The remaining catalogue premise is the completeness of the sixteen
specified masks up to vertex permutation. -/
theorem nineteen_bounds
    (h17 : Hypergraph.cliqueExtremalNumber 17 3 4 ≤ 405)
    (h18 : Hypergraph.cliqueExtremalNumber 18 3 4 ≤ 486)
    (catalogue : ∀ K : Finset (Finset (Fin 18)), K.IsUniform 3 →
      ¬ K.ContainsCompleteHypergraph 3 4 → K.card = 486 →
      ∃ (old : Nat) (π : Equiv.Perm (Fin 18)), old ∈ seeds ∧ CarriesMask K π old) :
    573 ≤ Hypergraph.cliqueExtremalNumber 19 3 4 ∧ Hypergraph.cliqueExtremalNumber 19 3 4 ≤ 575 := by
  refine ⟨lower_nineteen,upper_575_of_catalog h17 h18 ?_⟩
  intro K hu hf hc
  obtain ⟨old,π,member,carries⟩ := catalogue K hu hf hc
  exact blocks_of_mask K π old carries (numeric member)

end FleetHelpers.NineteenCatalogue
