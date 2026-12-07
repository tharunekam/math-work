import FleetHelpers.FiniteEdgeModels
import LeanFlagAlgebras.Core.Examples.FullSevenConverged.TetrahedronDifferential

namespace FleetHelpers.JeongTetrahedron

open FlagAlgebras.Core FlagAlgebras.Core.Tetrahedron.FullSevenConverged

theorem finite (n : ℕ) : Hypergraph.cliqueExtremalNumber n 3 4 = exTetra n := by
  apply FiniteEdgeModels.extremal_eq (by decide) (Sym3Graph.edges (n := n)) (exTetra n)
  · exact fun G => G.edges_valid
  · exact fun H hu => ⟨⟨H, hu⟩, rfl⟩
  · exact fun G h => edges_card_le_exTetra (G := G) h
  · exact exists_exTetra n

theorem density_eq {d : ℝ} (hd : Erdos712.HasDensity 4 3 d) : d = tetraTuranDensity :=
  FiniteEdgeModels.limit_eq finite hd tendsto_tetraTuranDensity

theorem certified_upper {d : ℝ} (hd : Erdos712.HasDensity 4 3 d) :
    d ≤ 14993367693127837 / 26880000000000000 := by
  rw [density_eq hd]
  exact tetraTuranDensity_le_certValue

end FleetHelpers.JeongTetrahedron
