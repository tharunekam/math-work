import FleetHelpers.OrderTen
import FleetHelpers.RoundedDeletion

/-! The finite endpoint used here agrees with the complement of the covering
number `C(10,7,6) = 45` in Applegate, Rains and Sloane, *On Asymmetric
Coverings and Covering Numbers*, J. Combinatorial Designs 11 (2003), p. 226.
The Lean proof uses the registered ten-vertex classification. -/

namespace FleetHelpers.Erdos712

/-- Transfer the exact ten-vertex count through rounded deletion up to order 64. -/
theorem tetrahedron_density_le_order_sixty_four {d : ℝ} (hd : HasDensity 4 3 d) :
    d ≤ 2133 / 3472 :=
  RoundedDeletion.density_le_from_ten FleetHelpers.extremal_ten_upper hd

theorem tetrahedron_limit_in_rounded_order_ten_interval :
    ∃ d ∈ Set.Icc (5 / 9 : ℝ) (2133 / 3472), HasDensity 4 3 d := by
  obtain ⟨d, hd⟩ := exists_density 4 3
  exact ⟨d, ⟨FleetHelpers.Tripartite.five_ninths_le_limit hd,
    tetrahedron_density_le_order_sixty_four hd⟩, hd⟩

end FleetHelpers.Erdos712
