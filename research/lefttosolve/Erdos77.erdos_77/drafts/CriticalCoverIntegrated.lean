import Support
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div

/-! This import-compatible variant uses the exact frozen Support module.
The finite critical-cover proof body is unchanged from Checkpoint1. -/

/-!
Incidence lower bounds for Ramsey-critical graphs. These are finite graph
consequences and do not assert existence or a value of the Ramsey growth limit.
-/

namespace Erdos77Critical

open scoped BigOperators

variable {V : Type*}

open scoped Classical in
/-- A cover by sets of the same size has at least as many incidences as vertices. -/
theorem card_le_uniform_family_cover [Fintype V] (family : Finset (Finset V))
    (n : ℕ) (hcard : ∀ s ∈ family, s.card = n)
    (hcover : ∀ v : V, ∃ s ∈ family, v ∈ s) :
    Fintype.card V ≤ n * family.card := by
  classical
  have hsub : (Finset.univ : Finset V) ⊆ family.biUnion id := by
    intro v _
    obtain ⟨s, hs, hv⟩ := hcover v
    exact Finset.mem_biUnion.mpr ⟨s, hs, hv⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ (family.biUnion id).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ family, s.card := Finset.card_biUnion_le
    _ = family.card * n := Finset.sum_const_nat hcard
    _ = n * family.card := Nat.mul_comm _ _

open scoped Classical in
/-- If the `n`-cliques cover every vertex, their incidences number at least `|V|`. -/
theorem card_le_clique_incidence_of_cover [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (hcover : ∀ v : V, ∃ s : Finset V, v ∈ s ∧ G.IsNClique n s) :
    Fintype.card V ≤ n * (G.cliqueFinset n).card := by
  classical
  apply card_le_uniform_family_cover (G.cliqueFinset n) n
  · intro s hs
    exact (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq
  · intro v
    obtain ⟨s, hv, hs⟩ := hcover v
    exact ⟨s, SimpleGraph.mem_cliqueFinset_iff.mpr hs, hv⟩

open scoped Classical in
/-- A two-color avoider which cannot be extended by one vertex has at least
`2|V|` incidences with monochromatic cliques one vertex smaller. -/
theorem two_card_le_smaller_clique_incidence_of_no_extension [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hExtension : ∀ H : SimpleGraph (Option V),
      ¬ (H.CliqueFree (n + 1) ∧ Hᶜ.CliqueFree (n + 1))) :
    2 * Fintype.card V ≤
      n * ((G.cliqueFinset n).card + (Gᶜ.cliqueFinset n).card) := by
  classical
  have hcover := Erdos77Research.both_colors_cover_of_no_extension
    (G := G) (n := n) hG hGc hExtension
  have hred : Fintype.card V ≤ n * (G.cliqueFinset n).card :=
    card_le_clique_incidence_of_cover G n (fun v => (hcover v).1)
  have hblue : Fintype.card V ≤ n * (Gᶜ.cliqueFinset n).card :=
    card_le_clique_incidence_of_cover Gᶜ n (fun v => (hcover v).2)
  calc
    2 * Fintype.card V = Fintype.card V + Fintype.card V := Nat.two_mul _
    _ ≤ n * (G.cliqueFinset n).card + n * (Gᶜ.cliqueFinset n).card :=
      Nat.add_le_add hred hblue
    _ = n * ((G.cliqueFinset n).card + (Gᶜ.cliqueFinset n).card) := (Nat.mul_add _ _ _).symm

open scoped Classical in
/-- Keeping the two colors separate gives the stronger integer-rounded bound. -/
theorem two_ceil_card_le_smaller_clique_count_of_no_extension [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 0 < n)
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (hExtension : ∀ H : SimpleGraph (Option V),
      ¬ (H.CliqueFree (n + 1) ∧ Hᶜ.CliqueFree (n + 1))) :
    2 * (Fintype.card V ⌈/⌉ n) ≤
      (G.cliqueFinset n).card + (Gᶜ.cliqueFinset n).card := by
  classical
  have hcover := Erdos77Research.both_colors_cover_of_no_extension
    (G := G) (n := n) hG hGc hExtension
  have hred := (ceilDiv_le_iff_le_mul hn).mpr
    (card_le_clique_incidence_of_cover G n (fun v => (hcover v).1))
  have hblue := (ceilDiv_le_iff_le_mul hn).mpr
    (card_le_clique_incidence_of_cover Gᶜ n (fun v => (hcover v).2))
  simpa only [Nat.two_mul] using Nat.add_le_add hred hblue

/-- The exact finite Ramsey property prevents a one-vertex extension when the
new order reaches the diagonal Ramsey number. -/
theorem no_extension_of_ramsey_card [Fintype V] (n : ℕ)
    (hcard : SimpleGraph.diagonalRamsey (n + 1) ≤ Fintype.card V + 1) :
    ∀ H : SimpleGraph (Option V),
      ¬ (H.CliqueFree (n + 1) ∧ Hᶜ.CliqueFree (n + 1)) := by
  intro H
  apply Erdos77Bounds.diagonalRamsey_property_of_card (n + 1) _ H
  simpa only [Fintype.card_option] using hcard

private theorem critical_order_reaches_ramsey (n : ℕ) :
    SimpleGraph.diagonalRamsey (n + 1) ≤
      Fintype.card (Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)) + 1 := by
  have hR : 1 ≤ SimpleGraph.diagonalRamsey (n + 1) :=
    (Nat.succ_le_succ (Nat.zero_le n)).trans (Erdos77Bounds.le_diagonalRamsey (n + 1))
  simp only [Fintype.card_fin, Nat.sub_add_cancel hR, le_refl]

/-- Every vertex of an actual Ramsey-critical graph belongs to a smaller
clique in each color. Here the graph has exactly `R(n+1)-1` vertices. -/
theorem diagonal_critical_both_colors_cover (n : ℕ)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)))
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1))
    (v : Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)) :
    (∃ s : Finset (Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)),
      v ∈ s ∧ G.IsNClique n s) ∧
    (∃ t : Finset (Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)),
      v ∈ t ∧ Gᶜ.IsNClique n t) :=
  Erdos77Research.both_colors_cover_of_no_extension (G := G) (n := n) hG hGc
    (no_extension_of_ramsey_card n (critical_order_reaches_ramsey n)) v

open scoped Classical in
/-- Exact incidence lower bound at the genuine Ramsey threshold. -/
theorem diagonal_critical_clique_incidence (n : ℕ)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)))
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1)) :
    2 * (SimpleGraph.diagonalRamsey (n + 1) - 1) ≤
      n * ((G.cliqueFinset n).card + (Gᶜ.cliqueFinset n).card) := by
  simpa only [Fintype.card_fin] using
    two_card_le_smaller_clique_incidence_of_no_extension (G := G) (n := n) hG hGc
      (no_extension_of_ramsey_card n (critical_order_reaches_ramsey n))

open scoped Classical in
/-- At the threshold each color separately contributes at least the ceiling
of the vertex count divided by the smaller clique size. -/
theorem diagonal_critical_clique_count (n : ℕ) (hn : 0 < n)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)))
    (hG : G.CliqueFree (n + 1)) (hGc : Gᶜ.CliqueFree (n + 1)) :
    2 * ((SimpleGraph.diagonalRamsey (n + 1) - 1) ⌈/⌉ n) ≤
      (G.cliqueFinset n).card + (Gᶜ.cliqueFinset n).card := by
  simpa only [Fintype.card_fin] using
    two_ceil_card_le_smaller_clique_count_of_no_extension (G := G) (n := n) hn hG hGc
      (no_extension_of_ramsey_card n (critical_order_reaches_ramsey n))

open scoped Classical in
/-- Such critical graphs exist for every positive diagonal Ramsey parameter;
the incidence bound therefore has actual graph witnesses. -/
theorem exists_diagonal_critical_clique_incidence (n : ℕ) :
    ∃ G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (n + 1) - 1)),
      G.CliqueFree (n + 1) ∧ Gᶜ.CliqueFree (n + 1) ∧
        2 * (SimpleGraph.diagonalRamsey (n + 1) - 1) ≤
          n * ((G.cliqueFinset n).card + (Gᶜ.cliqueFinset n).card) := by
  obtain ⟨G, hG, hGc⟩ := Erdos77Bounds.exists_critical_graph (Nat.succ_pos n)
  exact ⟨G, hG, hGc, diagonal_critical_clique_incidence n G hG hGc⟩

end Erdos77Critical

#print axioms Erdos77Critical.card_le_uniform_family_cover
#print axioms Erdos77Critical.card_le_clique_incidence_of_cover
#print axioms Erdos77Critical.two_card_le_smaller_clique_incidence_of_no_extension
#print axioms Erdos77Critical.two_ceil_card_le_smaller_clique_count_of_no_extension
#print axioms Erdos77Critical.no_extension_of_ramsey_card
#print axioms Erdos77Critical.diagonal_critical_both_colors_cover
#print axioms Erdos77Critical.diagonal_critical_clique_incidence
#print axioms Erdos77Critical.diagonal_critical_clique_count
#print axioms Erdos77Critical.exists_diagonal_critical_clique_incidence
