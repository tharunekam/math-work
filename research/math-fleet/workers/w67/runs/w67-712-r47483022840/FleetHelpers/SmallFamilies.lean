import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers.SmallFamilies

open Finset

def badFourSets {n : ℕ} (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (univ.powersetCard 4).filter fun S => S.powersetCard 3 ⊆ H

theorem lower_of_finite_table {n a : ℕ} (H : Finset (Finset (Fin n)))
    (hsub : H ⊆ (univ : Finset (Fin n)).powersetCard 3)
    (hcard : H.card = a) (hbad : badFourSets H = ∅) :
    a ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  have hfree : ¬ H.ContainsCompleteHypergraph 3 4 := by
    rintro ⟨S, hS, hcomplete⟩
    have hs : S ∈ badFourSets H := by
      rw [badFourSets, mem_filter]
      exact ⟨mem_powersetCard.mpr ⟨subset_univ S, hS⟩, hcomplete⟩
    rw [hbad] at hs
    exact notMem_empty _ hs
  rw [← hcard]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hsub, hfree⟩

/-- The balanced cyclic family on 6 labeled vertices, listed by its complement. -/
def family6 : Finset (Finset (Fin 6)) :=
  (univ.powersetCard 3) \ {{0, 2, 3}, {0, 1, 4}, {1, 3, 4}, {1, 2, 5},
    {0, 3, 5}, {2, 4, 5}}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem order6_lower : 14 ≤ Hypergraph.cliqueExtremalNumber 6 3 4 := by
  apply lower_of_finite_table family6
  · exact sdiff_subset
  · decide
  · decide

/-- The balanced cyclic family on 7 labeled vertices, listed by its complement. -/
def family7 : Finset (Finset (Fin 7)) :=
  (univ.powersetCard 3) \ {{0, 2, 3}, {0, 1, 4}, {1, 3, 4}, {1, 2, 5},
    {0, 3, 5}, {2, 4, 5}, {0, 2, 6}, {0, 3, 6},
    {2, 3, 6}, {1, 4, 6}, {0, 5, 6}, {3, 5, 6}}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem order7_lower : 23 ≤ Hypergraph.cliqueExtremalNumber 7 3 4 := by
  apply lower_of_finite_table family7
  · exact sdiff_subset
  · decide
  · decide

/-- The balanced cyclic family on 8 labeled vertices, listed by its complement. -/
def family8 : Finset (Finset (Fin 8)) :=
  (univ.powersetCard 3) \ {{0, 2, 3}, {0, 1, 4}, {1, 3, 4}, {1, 2, 5},
    {0, 3, 5}, {2, 4, 5}, {0, 2, 6}, {0, 3, 6},
    {2, 3, 6}, {1, 4, 6}, {0, 5, 6}, {3, 5, 6},
    {0, 1, 7}, {1, 3, 7}, {0, 4, 7}, {1, 4, 7},
    {3, 4, 7}, {2, 5, 7}, {1, 6, 7}, {4, 6, 7}}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem order8_lower : 36 ≤ Hypergraph.cliqueExtremalNumber 8 3 4 := by
  apply lower_of_finite_table family8
  · exact sdiff_subset
  · decide
  · decide

/-- The balanced cyclic family on 9 labeled vertices, listed by its complement. -/
def family9 : Finset (Finset (Fin 9)) :=
  (univ.powersetCard 3) \ {{0, 2, 3}, {0, 1, 4}, {1, 3, 4}, {1, 2, 5},
    {0, 3, 5}, {2, 4, 5}, {0, 2, 6}, {0, 3, 6},
    {2, 3, 6}, {1, 4, 6}, {0, 5, 6}, {3, 5, 6},
    {0, 1, 7}, {1, 3, 7}, {0, 4, 7}, {1, 4, 7},
    {3, 4, 7}, {2, 5, 7}, {1, 6, 7}, {4, 6, 7},
    {1, 2, 8}, {0, 3, 8}, {2, 4, 8}, {1, 5, 8},
    {2, 5, 8}, {4, 5, 8}, {0, 6, 8}, {3, 6, 8},
    {2, 7, 8}, {5, 7, 8}}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem order9_lower : 54 ≤ Hypergraph.cliqueExtremalNumber 9 3 4 := by
  apply lower_of_finite_table family9
  · exact sdiff_subset
  · decide
  · decide

end FleetHelpers.SmallFamilies
