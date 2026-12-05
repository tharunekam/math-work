import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! W67 disjoint five-clique continuation: a 29-triple covering of all
five-sets on eleven points gives 136 present triples. This is a finite
witness, not an exact asymptotic density. -/
namespace FleetHelpers.ElevenFiveWitness

open Finset

def missing : Finset (Finset (Fin 11)) :=
  {{1,2,3},{0,2,4},{3,4,5},{0,3,6},{1,5,6},{0,2,7},
   {1,3,7},{0,4,7},{2,4,7},{2,6,7},{1,4,8},{0,5,8},
   {2,6,8},{2,7,8},{6,7,8},{0,1,9},{2,5,9},{4,6,9},
   {5,7,9},{3,8,9},{0,1,10},{2,5,10},{4,6,10},{5,7,10},
   {3,8,10},{0,9,10},{1,9,10},{3,9,10},{8,9,10}}

def family : Finset (Finset (Fin 11)) :=
  univ.powersetCard 3 \\ missing

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem missing_card : missing.card = 29 := by decide +kernel

theorem family_card : family.card = 136 := by decide +kernel

theorem family_free : ¬ family.ContainsCompleteHypergraph 3 5 := by
  have hfinite : ∀ Q ∈ (univ : Finset (Fin 11)).powersetCard 5,
      ¬ Q.powersetCard 3 ⊆ family := by decide +kernel
  rintro ⟨Q,hQ,hsub⟩
  exact hfinite Q (mem_powersetCard.mpr ⟨subset_univ _,hQ⟩) hsub

theorem eleven_lower : 136 ≤ Hypergraph.cliqueExtremalNumber 11 3 5 := by
  rw [← family_card]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨mem_powerset.mpr sdiff_subset, family_free⟩

end FleetHelpers.ElevenFiveWitness
