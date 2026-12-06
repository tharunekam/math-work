import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import FleetHelpers.Deletion

/-! The projective plane of order three supplies a 52-triple covering
of all five-sets. This finite statement is not a limiting density.
The upper bound is conditional on the previous order-twelve registration. -/
namespace FleetHelpers.ThirteenFiveWitness

open Finset

def missing : Finset (Finset (Fin 13)) :=
  {{0,1,2},{0,1,3},{0,2,3},{0,4,5},{0,4,6},{0,5,6},
   {0,7,8},{0,7,9},{0,8,9},{0,10,11},{0,10,12},{0,11,12},
   {1,2,3},{1,4,7},{1,4,10},{1,5,8},{1,5,11},{1,6,9},
   {1,6,12},{1,7,10},{1,8,11},{1,9,12},{2,4,8},{2,4,12},
   {2,5,9},{2,5,10},{2,6,7},{2,6,11},{2,7,11},{2,8,12},
   {2,9,10},{3,4,9},{3,4,11},{3,5,7},{3,5,12},{3,6,8},
   {3,6,10},{3,7,12},{3,8,10},{3,9,11},{4,5,6},{4,7,10},
   {4,8,12},{4,9,11},{5,7,12},{5,8,11},{5,9,10},{6,7,11},
   {6,8,10},{6,9,12},{7,8,9},{10,11,12}}

def family : Finset (Finset (Fin 13)) :=
  univ.powersetCard 3 \ missing

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem missing_card : missing.card = 52 := by decide +kernel

theorem family_card : family.card = 234 := by decide +kernel

theorem family_free : ¬ family.ContainsCompleteHypergraph 3 5 := by
  have hfinite : ∀ Q ∈ (univ : Finset (Fin 13)).powersetCard 5,
      ¬ Q.powersetCard 3 ⊆ family := by decide +kernel
  rintro ⟨Q,hQ,hsub⟩
  exact hfinite Q (mem_powersetCard.mpr ⟨subset_univ _,hQ⟩) hsub

theorem thirteen_lower : 234 ≤ Hypergraph.cliqueExtremalNumber 13 3 5 := by
  rw [← family_card]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨sdiff_subset,family_free⟩

theorem thirteen_exact_of_twelve
    (h12 : Hypergraph.cliqueExtremalNumber 12 3 5 ≤ 180) :
    Hypergraph.cliqueExtremalNumber 13 3 5 = 234 := by
  apply Nat.le_antisymm _ thirteen_lower
  have h13 : Hypergraph.cliqueExtremalNumber 13 3 5 * 10 ≤
      13 * Hypergraph.cliqueExtremalNumber 12 3 5 :=
    FleetHelpers.Deletion.deletion_count 12 3 5 (by decide)
  omega

end FleetHelpers.ThirteenFiveWitness
