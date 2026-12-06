import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! The complement of a 70-triple covering extending PG(2,3) by
an explicit 18-pair transversal. This proves only the finite lower
bound, not the exclusion of arbitrary other 14-point coverings. -/
namespace FleetHelpers.FourteenFiveWitness

open Finset

def missing : Finset (Finset (Fin 14)) :=
  {{0,1,2},{0,1,3},{0,2,3},{0,4,5},{0,4,6},{0,5,6},
   {0,7,8},{0,7,9},{0,8,9},{0,10,11},{0,10,12},{0,11,12},
   {1,2,3},{1,4,7},{1,4,10},{1,5,8},{1,5,11},{1,6,9},
   {1,6,12},{1,7,10},{1,8,11},{1,9,12},{2,4,8},{2,4,12},
   {2,5,9},{2,5,10},{2,6,7},{2,6,11},{2,7,11},{2,8,12},
   {2,9,10},{3,4,9},{3,4,11},{3,5,7},{3,5,12},{3,6,8},
   {3,6,10},{3,7,12},{3,8,10},{3,9,11},{4,5,6},{4,7,10},
   {4,8,12},{4,9,11},{5,7,12},{5,8,11},{5,9,10},{6,7,11},
   {6,8,10},{6,9,12},{7,8,9},{10,11,12},
   {1,2,13},{0,3,13},{4,5,13},{7,9,13},{10,11,13},{10,12,13},
   {0,6,13},{5,6,13},{4,6,13},{11,12,13},{8,9,13},{7,8,13},
   {0,2,13},{0,1,13},{1,3,13},{0,4,13},{2,3,13},{0,5,13}}

def family : Finset (Finset (Fin 14)) :=
  univ.powersetCard 3 \ missing

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem missing_card : missing.card = 70 := by decide +kernel
theorem family_card : family.card = 294 := by decide +kernel
theorem family_free : ¬ family.ContainsCompleteHypergraph 3 5 := by
  have hfinite : ∀ Q ∈ (univ : Finset (Fin 14)).powersetCard 5,
      ¬ Q.powersetCard 3 ⊆ family := by decide +kernel
  rintro ⟨Q,hQ,hsub⟩
  exact hfinite Q (mem_powersetCard.mpr ⟨subset_univ _,hQ⟩) hsub

theorem fourteen_lower : 294 ≤ Hypergraph.cliqueExtremalNumber 14 3 5 := by
  rw [← family_card]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨sdiff_subset,family_free⟩

end FleetHelpers.FourteenFiveWitness
