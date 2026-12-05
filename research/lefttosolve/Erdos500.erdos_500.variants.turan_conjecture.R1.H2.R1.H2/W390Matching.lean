import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Tactic

/-! A matching of triples illustrates the difference between deleting vertices
that hit all bad four-sets and editing triples to remove the same witnesses. -/

namespace W390Matching

abbrev Vertex (k : ℕ) := Fin k × Fin 4

def block {k : ℕ} (i : Fin k) : Finset (Vertex k) :=
  ({i} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin 4))

def edge {k : ℕ} (i : Fin k) : Finset (Vertex k) :=
  ({i} : Finset (Fin k)) ×ˢ ((Finset.univ : Finset (Fin 4)).erase 3)

def matching (k : ℕ) : Finset (Finset (Vertex k)) := Finset.univ.image edge

def oneEdgeSets (k : ℕ) : Finset (Finset (Vertex k)) :=
  (Finset.univ.powersetCard 4).filter (fun S => ((matching k).hypergraphInduce S).card = 1)

theorem mem_block {k : ℕ} (i : Fin k) (x : Vertex k) : x ∈ block i ↔ x.1 = i := by
  rcases x with ⟨j, a⟩
  simp only [block, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]

theorem mem_edge {k : ℕ} (i : Fin k) (x : Vertex k) :
    x ∈ edge i ↔ x.1 = i ∧ x.2 ≠ 3 := by
  rcases x with ⟨j, a⟩
  simp only [edge, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]

theorem block_card {k : ℕ} (i : Fin k) : (block i).card = 4 := by
  simp [block]

theorem edge_card {k : ℕ} (i : Fin k) : (edge i).card = 3 := by
  simp [edge, Finset.card_erase_of_mem]

theorem edge_mem_matching {k : ℕ} (i : Fin k) : edge i ∈ matching k :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem edge_zero {k : ℕ} (i : Fin k) : (i, (0 : Fin 4)) ∈ edge i :=
  (mem_edge i _).mpr ⟨rfl, by
    change (0 : Fin 4) ≠ 3
    decide⟩

theorem edge_injective {k : ℕ} : Function.Injective (edge (k := k)) := by
  intro i j h
  have h' : (i, (0 : Fin 4)) ∈ edge j := h ▸ edge_zero i
  exact ((mem_edge j _).mp h').1

theorem matching_card (k : ℕ) : (matching k).card = k := by
  rw [matching, Finset.card_image_of_injective _ edge_injective, Finset.card_univ, Fintype.card_fin]

theorem matching_uniform (k : ℕ) : matching k ⊆ Finset.univ.powersetCard 3 := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, edge_card i⟩

theorem block_induces_edge {k : ℕ} (i : Fin k) :
    (matching k).hypergraphInduce (block i) = {edge i} := by
  ext e
  simp only [Finset.mem_singleton]
  constructor
  · intro he
    obtain ⟨hem, sub⟩ := Finset.mem_filter.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hem
    have eq := (mem_block i _).mp (sub (edge_zero j))
    exact congrArg edge eq
  · rintro rfl
    apply Finset.mem_filter.mpr
    refine ⟨edge_mem_matching i, ?_⟩
    intro x hx
    exact (mem_block i x).mpr ((mem_edge i x).mp hx).1

theorem mem_oneEdgeSets {k : ℕ} (S : Finset (Vertex k)) :
    S ∈ oneEdgeSets k ↔ S.card = 4 ∧ ((matching k).hypergraphInduce S).card = 1 := by
  simp only [oneEdgeSets, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]

theorem block_is_bad {k : ℕ} (i : Fin k) : block i ∈ oneEdgeSets k := by
  apply (mem_oneEdgeSets _).mpr
  exact ⟨block_card i, by rw [block_induces_edge, Finset.card_singleton]⟩

/-- Every vertex set meeting every witness has at least a quarter of the vertices. -/
theorem vertex_cover_lower {k : ℕ} (X : Finset (Vertex k))
    (hX : ∀ S ∈ oneEdgeSets k, ∃ x ∈ S, x ∈ X) : k ≤ X.card := by
  have sub : (Finset.univ : Finset (Fin k)) ⊆ X.image Prod.fst := by
    intro i _
    obtain ⟨x, hx, hX'⟩ := hX (block i) (block_is_bad i)
    exact Finset.mem_image.mpr ⟨x, hX', (mem_block i x).mp hx⟩
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ ≤ (X.image Prod.fst).card := Finset.card_le_card sub
    _ ≤ X.card := Finset.card_image_le

private theorem edges_disjoint {k : ℕ} {i j : Fin k} (h : i ≠ j) : Disjoint (edge i) (edge j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  exact h (((mem_edge i x).mp hi).1.symm.trans ((mem_edge j x).mp hj).1)

private theorem unique_edge {k : ℕ} {S : Finset (Vertex k)} (hs : S.card = 4)
    {i j : Fin k} (hi : edge i ⊆ S) (hj : edge j ⊆ S) : i = j := by
  by_contra ne
  have h := Finset.card_le_card (Finset.union_subset hi hj)
  rw [Finset.card_union_of_disjoint (edges_disjoint ne), edge_card, edge_card, hs] at h
  omega

theorem induced_le_one {k : ℕ} (S : Finset (Vertex k)) (hs : S.card = 4) :
    ((matching k).hypergraphInduce S).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he t ht
  obtain ⟨hem, es⟩ := Finset.mem_filter.mp he
  obtain ⟨htm, ts⟩ := Finset.mem_filter.mp ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hem
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htm
  exact congrArg edge (unique_edge hs es ts)

theorem no_tetrahedron (k : ℕ) : ¬ (matching k).ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S, hs, complete⟩
  have sub : S.powersetCard 3 ⊆ (matching k).hypergraphInduce S := by
    intro e he
    exact Finset.mem_filter.mpr ⟨complete he, (Finset.mem_powersetCard.mp he).1⟩
  have hle := Finset.card_le_card sub
  have faces : (S.powersetCard 3).card = 4 := by
    simpa only [Finset.card_powersetCard, hs] using (show (4 : ℕ).choose 3 = 4 by decide)
  have upper := induced_le_one S hs
  omega

/-- A one-edge four-set consists of one matching edge and any fourth vertex
outside it. Different matching edges yield disjoint collections of witnesses. -/
theorem oneEdgeSets_card (k : ℕ) : (oneEdgeSets k).card = k * (k * 4 - 3) := by
  classical
  let extend := fun i : Fin k => ((Finset.univ : Finset (Vertex k)).powersetCard 4).filter (edge i ⊆ ·)
  have eq : oneEdgeSets k = Finset.univ.biUnion extend := by
    ext S
    constructor
    · intro hS
      obtain ⟨hs, hc⟩ := (mem_oneEdgeSets S).mp hS
      have hex : 0 < ((matching k).hypergraphInduce S).card := by omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hex
      obtain ⟨hm, sub⟩ := Finset.mem_filter.mp he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩, sub⟩⟩
    · intro hS
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨h4, sub⟩ := Finset.mem_filter.mp hi
      have hs := (Finset.mem_powersetCard.mp h4).2
      have he : edge i ∈ (matching k).hypergraphInduce S := Finset.mem_filter.mpr ⟨edge_mem_matching i, sub⟩
      have hlo := Finset.card_pos.mpr ⟨edge i, he⟩
      have hhi := induced_le_one S hs
      exact (mem_oneEdgeSets S).mpr ⟨hs, by omega⟩
  have disj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint extend := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro S hi hj
    obtain ⟨h4, es⟩ := Finset.mem_filter.mp hi
    have hs := (Finset.mem_powersetCard.mp h4).2
    exact ne (unique_edge hs es (Finset.mem_filter.mp hj).2)
  have hcard : ∀ i : Fin k, (extend i).card = k * 4 - 3 := by
    intro i
    have h := Finset.card_filter_powersetCard_subset (edge i) Finset.univ 4
      (Finset.subset_univ _) (by simpa only [edge_card] using (show (3 : ℕ) ≤ 4 by decide))
    simpa [extend, edge_card, Vertex, Fintype.card_prod] using h
  rw [eq, Finset.card_biUnion disj]
  simp [hcard]

theorem empty_clean (k : ℕ) :
    ¬ (∅ : Finset (Finset (Vertex k))).ContainsCompleteHypergraph 3 4 ∧
      ∀ S : Finset (Vertex k), S.card = 4 →
        ((∅ : Finset (Finset (Vertex k))).hypergraphInduce S).card ≠ 1 := by
  constructor
  · rintro ⟨S, hs, complete⟩
    have hle := Finset.card_le_card complete
    have faces : (S.powersetCard 3).card = 4 := by
      simpa only [Finset.card_powersetCard, hs] using (show (4 : ℕ).choose 3 = 4 by decide)
    rw [faces, Finset.card_empty] at hle
    omega
  · intro S _
    simp [Finset.hypergraphInduce]

/-- Deleting the matching costs exactly one triple per block. -/
theorem edits_to_empty (k : ℕ) :
    (matching k \ (∅ : Finset (Finset (Vertex k)))).card +
      ((∅ : Finset (Finset (Vertex k))) \ matching k).card = k := by
  simp [matching_card]

end W390Matching
