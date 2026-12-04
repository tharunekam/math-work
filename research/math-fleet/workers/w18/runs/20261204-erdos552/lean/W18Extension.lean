import W18Counting

/-!
# A barrier to extending diameter-two C₄-free graphs

These lemmas concern a specific construction strategy for Erdős 552(ii).
They do not settle the Ramsey conjecture.  If a graph on the old vertices
has diameter at most two, then every added vertex in a C₄-free extension
has at most two old neighbors.  Consequently a high-minimum-degree extension
must add many vertices at once.
-/

namespace W18Extension

open SimpleGraph Finset

variable {V : Type*} (G : SimpleGraph V)

/-- The induced graph on `S` has a path of length at most two between every
pair of distinct vertices. This form avoids assuming connectivity of `G`. -/
def OldDiameterTwo (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b →
    ∃ w ∈ S, G.Adj a w ∧ G.Adj b w

/-- Among any three old vertices, some pair has an old common neighbor.
Equivalently, the graph of pairs of old vertices with zero old codegree
is triangle-free. -/
def ZeroCodegreeTriangleFree (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    (∃ w ∈ S, G.Adj a w ∧ G.Adj b w) ∨
    (∃ w ∈ S, G.Adj a w ∧ G.Adj c w) ∨
    (∃ w ∈ S, G.Adj b w ∧ G.Adj c w)

/-- Diameter at most two implies the weaker codegree hypothesis. -/
theorem OldDiameterTwo.zeroCodegreeTriangleFree (S : Finset V)
    (hdiam : OldDiameterTwo G S) : ZeroCodegreeTriangleFree G S := by
  classical
  intro a ha b hb c hc _hab hac hbc
  by_cases hac' : G.Adj a c
  · by_cases hbc' : G.Adj b c
    · exact Or.inl ⟨c, hc, hac', hbc'⟩
    · exact Or.inr (Or.inr (hdiam b hb c hc hbc hbc'))
  · exact Or.inr (Or.inl (hdiam a ha c hc hac hac'))

/-- A vertex outside `S` cannot share two nonadjacent old neighbors: the
old diameter-two path would complete a four-cycle. -/
theorem old_neighbors_adj (S : Finset V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hdiam : OldDiameterTwo G S)
    {v a b : V} (hv : v ∉ S) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b) : G.Adj a b := by
  by_contra hnab
  obtain ⟨w, hw, haw, hbw⟩ := hdiam a ha b hb hab hnab
  have hvw : v = w := W18Counting.common_neighbor_unique G hC4 hab
    hva.symm hvb.symm haw hbw
  exact hv (hvw.symm ▸ hw)

variable [DecidableRel G.Adj]

/-- The extension bound uses only the triangle-free zero-codegree condition. -/
theorem old_neighbors_card_le_two_of_zeroCodegree (S : Finset V)
    (hC4 : ¬ (cycleGraph 4).IsContained G)
    (hzero : ZeroCodegreeTriangleFree G S)
    {v : V} (hv : v ∉ S) : (S.filter (G.Adj v)).card ≤ 2 := by
  by_contra h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge h)
  obtain ⟨haS, hva⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hvb⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcS, hvc⟩ := Finset.mem_filter.mp hc
  rcases hzero a haS b hbS c hcS hab hac hbc with h | h | h
  · obtain ⟨w, hw, haw, hbw⟩ := h
    have hvw : v = w := W18Counting.common_neighbor_unique G hC4 hab
      hva.symm hvb.symm haw hbw
    exact hv (hvw.symm ▸ hw)
  · obtain ⟨w, hw, haw, hcw⟩ := h
    have hvw : v = w := W18Counting.common_neighbor_unique G hC4 hac
      hva.symm hvc.symm haw hcw
    exact hv (hvw.symm ▸ hw)
  · obtain ⟨w, hw, hbw, hcw⟩ := h
    have hvw : v = w := W18Counting.common_neighbor_unique G hC4 hbc
      hvb.symm hvc.symm hbw hcw
    exact hv (hvw.symm ▸ hw)

/-- Any new vertex has at most two neighbors in an old diameter-two graph
when the entire extension remains C₄-free. -/
theorem old_neighbors_card_le_two (S : Finset V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hdiam : OldDiameterTwo G S)
    {v : V} (hv : v ∉ S) : (S.filter (G.Adj v)).card ≤ 2 := by
  exact old_neighbors_card_le_two_of_zeroCodegree G S hC4
    (OldDiameterTwo.zeroCodegreeTriangleFree G S hdiam) hv

variable [Fintype V] [DecidableEq V]

/-- The two contributions to the degree of a new vertex are its old neighbors
and its degree in the graph induced by the new vertices. -/
theorem degree_partition (S : Finset V) (v : ↥((↑S : Set V)ᶜ)) :
    G.degree v = (S.filter (G.Adj v)).card +
      (G.induce (↑S : Set V)ᶜ).degree v := by
  classical
  have hold : (G.neighborFinset v).filter (fun w => w ∈ S) =
      S.filter (G.Adj v) := by
    ext w
    simp [and_comm]
  have hnew : (G.induce (↑S : Set V)ᶜ).degree v =
      ((G.neighborFinset v).filter (fun w => w ∉ S)).card := by
    have hm := congrArg Finset.card
      (G.map_neighborFinset_induce (s := (↑S : Set V)ᶜ) v)
    simp only [Finset.card_map, card_neighborFinset_eq_degree] at hm
    rw [hm]
    congr 1
    ext w
    simp
  rw [hnew, ← hold, ← card_neighborFinset_eq_degree]
  exact (Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset v) (fun w => w ∈ S)).symm

/-- Removing the old part costs every new vertex at most two neighbors under
the zero-codegree hypothesis, irrespective of the number of old vertices. -/
theorem new_degree_lower_of_zeroCodegree (S : Finset V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hzero : ZeroCodegreeTriangleFree G S)
    (d : ℕ) (hdeg : ∀ v : V, d ≤ G.degree v) (v : ↥((↑S : Set V)ᶜ)) :
    d - 2 ≤ (G.induce (↑S : Set V)ᶜ).degree v := by
  have hv : (v : V) ∉ S := v.property
  have hb := old_neighbors_card_le_two_of_zeroCodegree G S hC4 hzero hv
  have hp := degree_partition G S v
  have hd := hdeg v
  omega

/-- A C₄-free extension with the old zero-codegree hypothesis must add at least
`(d-2)(d-3)+1` vertices if its minimum degree is `d`. Natural subtraction makes
the statement include the small-degree cases without extra side conditions. -/
theorem new_vertices_lower_of_zeroCodegree (S : Finset V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hzero : ZeroCodegreeTriangleFree G S)
    (d : ℕ) (hdeg : ∀ v : V, d ≤ G.degree v) (hnew : ∃ v : V, v ∉ S) :
    (d - 2) * (d - 3) + 1 ≤ (Finset.univ \ S).card := by
  classical
  obtain ⟨v, hv⟩ := hnew
  have : Nonempty ↥((↑S : Set V)ᶜ) := ⟨⟨v, hv⟩⟩
  have hC4new : ¬ (cycleGraph 4).IsContained (G.induce (↑S : Set V)ᶜ) := by
    intro h
    exact hC4 (h.trans ⟨SimpleGraph.Copy.induce G (↑S : Set V)ᶜ⟩)
  have hm := W18Counting.min_degree_moore_bound (G.induce (↑S : Set V)ᶜ)
    hC4new (d - 2) (new_degree_lower_of_zeroCodegree G S hC4 hzero d hdeg)
  have hcard : Fintype.card ↥((↑S : Set V)ᶜ) = (Finset.univ \ S).card := by
    rw [← Set.toFinset_card]
    congr 1
    ext w
    simp
  have hsub : d - 2 - 1 = d - 3 := by omega
  simpa only [hsub, hcard] using hm

/-- The minimum-degree consequence for an old diameter-two graph. -/
theorem new_degree_lower (S : Finset V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hdiam : OldDiameterTwo G S)
    (d : ℕ) (hdeg : ∀ v : V, d ≤ G.degree v) (v : ↥((↑S : Set V)ᶜ)) :
    d - 2 ≤ (G.induce (↑S : Set V)ᶜ).degree v :=
  new_degree_lower_of_zeroCodegree G S hC4
    (OldDiameterTwo.zeroCodegreeTriangleFree G S hdiam) d hdeg v

/-- The extension-size consequence for an old diameter-two graph. -/
theorem new_vertices_lower (S : Finset V)
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hdiam : OldDiameterTwo G S)
    (d : ℕ) (hdeg : ∀ v : V, d ≤ G.degree v) (hnew : ∃ v : V, v ∉ S) :
    (d - 2) * (d - 3) + 1 ≤ (Finset.univ \ S).card :=
  new_vertices_lower_of_zeroCodegree G S hC4
    (OldDiameterTwo.zeroCodegreeTriangleFree G S hdiam) d hdeg hnew

end W18Extension

#print axioms W18Extension.OldDiameterTwo.zeroCodegreeTriangleFree
#print axioms W18Extension.old_neighbors_adj
#print axioms W18Extension.old_neighbors_card_le_two_of_zeroCodegree
#print axioms W18Extension.old_neighbors_card_le_two
#print axioms W18Extension.degree_partition
#print axioms W18Extension.new_degree_lower_of_zeroCodegree
#print axioms W18Extension.new_vertices_lower_of_zeroCodegree
#print axioms W18Extension.new_degree_lower
#print axioms W18Extension.new_vertices_lower
