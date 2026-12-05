import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers

/-- Once there are at least `k` vertices, a clique-free family must omit an
`r`-edge from the complete family, whenever an admissible family exists. -/
theorem cliqueExtremalNumber_le_choose_sub_one {n r k : ℕ} (hk : k ≤ n) :
    Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r - 1 := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  obtain ⟨hH, hfree⟩ := Finset.mem_filter.mp hH
  have hk' : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk'
  have hproper : H ⊂ (Finset.univ : Finset (Fin n)).powersetCard r := by
    refine ⟨Finset.mem_powerset.mp hH, ?_⟩
    intro hback
    exact hfree ⟨S, hcard, (Finset.powersetCard_mono hS).trans hback⟩
  have hlt : H.card < n.choose r := by
    simpa using Finset.card_lt_card hproper
  omega

end FleetHelpers
