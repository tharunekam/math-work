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

/-- On exactly `k` vertices, deleting one edge is sufficient: the only
candidate vertex set for a `k`-clique is the entire ground set. -/
theorem cliqueExtremalNumber_on_clique_size (k r : ℕ) :
    Hypergraph.cliqueExtremalNumber k r k = k.choose r - 1 := by
  classical
  refine le_antisymm (cliqueExtremalNumber_le_choose_sub_one (le_refl k)) ?_
  by_cases hr : r ≤ k
  · let E := (Finset.univ : Finset (Fin k)).powersetCard r
    obtain ⟨e, he⟩ : E.Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using hr)
    have hfree : ¬ (E.erase e).ContainsCompleteHypergraph r k := by
      rintro ⟨S, hcard, hcover⟩
      have hfull : S = Finset.univ := S.eq_univ_of_card (by simpa using hcard)
      rw [hfull] at hcover
      exact Finset.notMem_erase e E (hcover he)
    calc
      k.choose r - 1 = (E.erase e).card := by
        rw [Finset.card_erase_of_mem he]
        simp [E]
      _ ≤ Hypergraph.cliqueExtremalNumber k r k := by
        unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
        apply Finset.le_sup
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.erase_subset e E), hfree⟩
  · simp [Nat.choose_eq_zero_of_lt (show k < r by omega)]

end FleetHelpers
