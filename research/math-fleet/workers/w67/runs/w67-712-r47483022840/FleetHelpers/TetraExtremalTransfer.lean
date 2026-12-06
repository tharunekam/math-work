import FleetHelpers.TetraExtremalDefinitions
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers.TetraExtremalTransfer

open FlagAlgebras.Core
open FlagAlgebras.Core.Tetrahedron.FullSevenConverged
open Filter

theorem tetra_iff {n : ℕ} (G : Sym3Graph n) :
    G.HasTetraSet ↔ G.edges.ContainsCompleteHypergraph 3 4 := by
  constructor
  · rintro ⟨S, hS, hall⟩
    refine ⟨S, hS, ?_⟩
    intro t ht
    exact hall t (Finset.mem_powersetCard.mp ht).1 (Finset.mem_powersetCard.mp ht).2
  · rintro ⟨S, hS, hsub⟩
    exact ⟨S, hS, fun t ht hc => hsub (Finset.mem_powersetCard.mpr ⟨ht, hc⟩)⟩

/-- The two finite maxima agree even at sizes below three. -/
theorem ex_eq_registered (n : ℕ) :
    exTetra n = Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  apply le_antisymm
  · obtain ⟨G, hfree, hcard⟩ := exists_exTetra n
    rw [← hcard]
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply Finset.le_sup (f := Finset.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, G.edges_valid e he⟩
    · exact fun h => hfree ((tetra_iff G).mpr h)
  · unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply Finset.sup_le
    intro H hH
    obtain ⟨hU, hfree⟩ := Finset.mem_filter.mp hH
    let G : Sym3Graph n := ⟨H, fun e he =>
      (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hU he)).2⟩
    exact edges_card_le_exTetra (G := G) (fun h => hfree ((tetra_iff G).mp h))

theorem registered_limit_iff (d : ℝ) :
    Tendsto (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
        atTop (nhds d) ↔
      Tendsto (fun n : ℕ => (exTetra n : ℝ) / n.choose 3) atTop (nhds d) := by
  simp only [ex_eq_registered]

theorem registered_limUnder :
    limUnder atTop (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3) =
      tetraTuranDensity := by
  unfold tetraTuranDensity
  simp only [ex_eq_registered]

end FleetHelpers.TetraExtremalTransfer
