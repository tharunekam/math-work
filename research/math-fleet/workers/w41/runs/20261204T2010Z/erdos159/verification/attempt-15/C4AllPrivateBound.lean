import C4PrivateCover
import C4RepresentativeEdges
import C4PowerArithmetic

/-!
# A cubic bound under the all-roots-private hypothesis

The selected maximum independent set must have a private representative at
every root. The proof combines the graph cover, the actual representative-edge
bound, and the separate arithmetic estimate. The structural hypothesis is
retained explicitly and is not claimed for arbitrary C4-free graphs.
-/

namespace Erdos159Research

open SimpleGraph

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- The restricted bound when every root has a specified private representative. -/
theorem all_private_card_sq_le_sixteen_cube [Fintype V]
    (hc4 : CommonNeighborUnique G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) (p : V → V)
    (hp : ∀ v ∈ I, PrivateNeighbor G I v (p v)) :
    (Fintype.card V) ^ 2 ≤ 16 * I.card ^ 3 := by
  have hC4 : ¬ (cycleGraph 4).IsContained G :=
    (not_cycleFour_contained_iff G).mpr hc4
  exact cover_square_le_sixteen_cube (Fintype.card V) I.card
    (representativeEdgePairs G I p).card
    (all_private_card_le_three_mul_add_edges G hC4 hI p hp)
    (representativeEdgePairs_card_sq_le G hC4 (fun _ hv => hv) p hp)

/-- Existence of a private neighbor at every root supplies the required selector. -/
theorem all_private_card_sq_le_sixteen_cube_of_exists [Fintype V]
    (hc4 : CommonNeighborUnique G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I)
    (hprivate : ∀ v ∈ I, ∃ x, PrivateNeighbor G I v x) :
    (Fintype.card V) ^ 2 ≤ 16 * I.card ^ 3 := by
  classical
  let p : V → V := fun v =>
    if hv : v ∈ I then Classical.choose (hprivate v hv) else v
  have hp : ∀ v ∈ I, PrivateNeighbor G I v (p v) := by
    intro v hv
    simpa only [p, dif_pos hv] using Classical.choose_spec (hprivate v hv)
  exact all_private_card_sq_le_sixteen_cube G hc4 hI p hp

end Erdos159Research
