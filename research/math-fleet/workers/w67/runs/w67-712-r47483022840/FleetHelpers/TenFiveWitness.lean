import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! W67 scheduled disjoint K5^3 ten-vertex witness. The exact complement
contains twenty missing triples and every five-set contains one. This gives
a finite lower bound of 100, not an asymptotic density or a root solution. -/

namespace FleetHelpers.TenFiveWitness

open Finset

def missing : Finset (Finset (Fin 10)) :=
  {{0,1,9},{0,3,5},{2,3,9},{1,3,4},{6,7,9},{1,5,9},{0,4,6},
   {4,8,9},{0,3,7},{1,2,6},{2,4,7},{4,5,6},{0,5,9},{0,5,7},
   {3,5,7},{0,1,5},{1,7,8},{3,6,8},{2,5,8},{0,2,8}}

def family : Finset (Finset (Fin 10)) :=
  univ.powersetCard 3 \ missing

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem missing_card : missing.card = 20 := by decide +kernel

theorem family_card : family.card = 100 := by decide +kernel

theorem family_free : ¬ family.ContainsCompleteHypergraph 3 5 := by
  have hfinite : ∀ Q ∈ (univ : Finset (Fin 10)).powersetCard 5,
      ¬ Q.powersetCard 3 ⊆ family := by decide +kernel
  rintro ⟨Q,hQ,hsub⟩
  exact hfinite Q (mem_powersetCard.mpr ⟨subset_univ _,hQ⟩) hsub

theorem ten_lower : 100 ≤ Hypergraph.cliqueExtremalNumber 10 3 5 := by
  rw [← family_card]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨mem_powerset.mpr sdiff_subset, family_free⟩

end FleetHelpers.TenFiveWitness
