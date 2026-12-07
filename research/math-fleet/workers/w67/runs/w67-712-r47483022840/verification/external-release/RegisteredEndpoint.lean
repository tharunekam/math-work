import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import LeanFlagAlgebras.Core.Examples.FullSevenConverged.TetrahedronExtremal

namespace FlagAlgebras.Core.Tetrahedron.FullSevenConverged.W67
open FlagAlgebras.Core Filter

/-- Both definitions forbid precisely a four-set all of whose triples are edges. -/
theorem registered_clique {n : ℕ} (G : Sym3Graph n) :
    G.edges.ContainsCompleteHypergraph 3 4 ↔ G.HasTetraSet := by
  constructor
  · rintro ⟨S, hS, hall⟩
    exact ⟨S, hS, fun t ht h3 => hall (Finset.mem_powersetCard.mpr ⟨ht,h3⟩)⟩
  · rintro ⟨S, hS, hall⟩
    refine ⟨S, hS, ?_⟩
    intro t ht
    obtain ⟨hsub,h3⟩ := Finset.mem_powersetCard.mp ht
    exact hall t hsub h3

/-- Equality of the two literal extrema for every vertex count, including n < 4. -/
theorem registered_extremum (n : ℕ) :
    Hypergraph.cliqueExtremalNumber n 3 4 = exTetra n := by
  classical
  refine le_antisymm ?_ ?_
  · unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply Finset.sup_le
    intro F hF
    obtain ⟨hsub,hfree⟩ := Finset.mem_filter.mp hF
    let G : Sym3Graph n := ⟨F, fun e he =>
      (Finset.mem_powersetCard.mp ((Finset.mem_powerset.mp hsub) he)).2⟩
    exact edges_card_le_exTetra (G := G) (fun hc => hfree ((registered_clique G).mpr hc))
  · obtain ⟨G,hfree,hsize⟩ := exists_exTetra n
    rw [← hsize]
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply Finset.le_sup (f := Finset.card)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,fun hc => hfree ((registered_clique G).mp hc)⟩
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e,G.edges_valid e he⟩

theorem registered_limit :
    Tendsto (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
      atTop (nhds tetraTuranDensity) := by
  simpa only [registered_extremum] using tendsto_tetraTuranDensity

#print axioms registered_clique
#print axioms registered_extremum
#print axioms registered_limit
end FlagAlgebras.Core.Tetrahedron.FullSevenConverged.W67
