import W390LinearRepair

/-! Pair codegree bounds the number of triples retained in a singleton-free repair. -/

namespace W390PairDegree

open W390

/-- Every vertex pair is contained in at most Δ edges. -/
def PairDegreeAtMost {n : ℕ} (G : Finset (Finset (Fin n))) (Δ : ℕ) : Prop :=
  ∀ p : Finset (Fin n), p.card = 2 → (G.filter (fun e => p ⊆ e)).card ≤ Δ

private theorem edge_at_vertex {n : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (no_single : ∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1)
    {e : Finset (Fin n)} (he : e ∈ H) (v : Fin n) :
    ∃ f ∈ H, v ∈ f ∧ f.erase v ⊆ e := by
  by_cases hv : v ∈ e
  · exact ⟨e, he, hv, fun _ hx => (Finset.mem_erase.mp hx).2⟩
  have ec := (Finset.mem_powersetCard.mp (hH he)).2
  have four : (insert v e).card = 4 := by rw [Finset.card_insert_of_notMem hv, ec]
  have ein : e ∈ H.hypergraphInduce (insert v e) :=
    Finset.mem_filter.mpr ⟨he, fun _ hx => Finset.mem_insert_of_mem hx⟩
  obtain ⟨f, fin, ne⟩ : ∃ f ∈ H.hypergraphInduce (insert v e), f ≠ e := by
    by_contra! all_equal
    have one : (H.hypergraphInduce (insert v e)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun a ha b hb => (all_equal a ha).trans (all_equal b hb).symm)
    have pos := Finset.card_pos.mpr ⟨e, ein⟩
    exact no_single _ four (by omega)
  obtain ⟨hf, sub⟩ := Finset.mem_filter.mp fin
  have fc := (Finset.mem_powersetCard.mp (hH hf)).2
  have vf : v ∈ f := by
    by_contra outside
    apply ne
    refine Finset.eq_of_subset_of_card_le ?_ (show e.card ≤ f.card by omega)
    intro x hx
    rcases Finset.mem_insert.mp (sub hx) with eq | old
    · exact (outside (eq ▸ hx)).elim
    · exact old
  refine ⟨f, hf, vf, ?_⟩
  intro x hx
  obtain ⟨different, xf⟩ := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (sub xf)).resolve_left different

/-- Count each retained edge once at each vertex. For fixed f and v ∈ f,
all possible original edges contain the pair f.erase v. -/
theorem retained_edge_bound {n Δ : ℕ} (G H : Finset (Finset (Fin n)))
    (degree : PairDegreeAtMost G Δ) (hH : H ⊆ Finset.univ.powersetCard 3)
    (no_single : ∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) :
    n * (G ∩ H).card ≤ 3 * Δ * ((G ∩ H).card + (H \ G).card) := by
  let pairs (f : Finset (Fin n)) (v : Fin n) :=
    (G.filter (fun e => f.erase v ⊆ e)).product {v}
  let block (f : Finset (Fin n)) := f.biUnion (pairs f)
  have cover : (G ∩ H).product (Finset.univ : Finset (Fin n)) ⊆ H.biUnion block := by
    rintro ⟨e, v⟩ in_product
    obtain ⟨inG, inH⟩ := Finset.mem_inter.mp (Finset.mem_product.mp in_product).1
    obtain ⟨f, hf, vf, sub⟩ := edge_at_vertex H hH no_single inH v
    apply Finset.mem_biUnion.mpr
    refine ⟨f, hf, Finset.mem_biUnion.mpr ⟨v, vf, ?_⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨inG, sub⟩, Finset.mem_singleton_self v⟩
  have bound (f : Finset (Fin n)) (hf : f ∈ H) : (block f).card ≤ 3 * Δ := by
    have fc := (Finset.mem_powersetCard.mp (hH hf)).2
    calc
      (block f).card ≤ ∑ v ∈ f, (pairs f v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ f, Δ := by
        apply Finset.sum_le_sum
        intro v hv
        have pair : (f.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, fc]
        simpa [pairs] using degree (f.erase v) pair
      _ = 3 * Δ := by simp [fc]
  have repair_edges := Finset.card_inter_add_card_sdiff H G
  rw [Finset.inter_comm H G] at repair_edges
  calc
    n * (G ∩ H).card = ((G ∩ H).product (Finset.univ : Finset (Fin n))).card := by
      simp [Nat.mul_comm]
    _ ≤ (H.biUnion block).card := Finset.card_le_card cover
    _ ≤ ∑ f ∈ H, (block f).card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ H, 3 * Δ := Finset.sum_le_sum bound
    _ = 3 * Δ * ((G ∩ H).card + (H \ G).card) := by simp [repair_edges, Nat.mul_comm]

/-- For n ≥ 6Δ the edit cost is at least the size of the original edge family. -/
theorem card_le_edits {n Δ : ℕ} (hn : 6 * Δ ≤ n) (G H : Finset (Finset (Fin n)))
    (degree : PairDegreeAtMost G Δ) (hH : H ⊆ Finset.univ.powersetCard 3)
    (no_single : ∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) :
    G.card ≤ editCost G H := by
  have capacity := retained_edge_bound G H degree hH no_single
  have parts := Finset.card_sdiff_add_card_inter G H
  change G.card ≤ (G \ H).card + (H \ G).card
  suffices retained : (G ∩ H).card ≤ (H \ G).card by omega
  by_contra! fewer
  have kept : 0 < (G ∩ H).card := by omega
  by_cases zero : Δ = 0
  · obtain ⟨e, he⟩ := Finset.card_pos.mp kept
    have ec := (Finset.mem_powersetCard.mp (hH (Finset.mem_inter.mp he).2)).2
    have room : e.card ≤ n := by simpa using Finset.card_le_univ e
    have positive := Nat.mul_pos (show 0 < n by omega) kept
    have impossible : n * (G ∩ H).card ≤ 0 := by simpa [zero] using capacity
    omega
  · have low := Nat.mul_le_mul_right (G ∩ H).card hn
    have strict := Nat.mul_lt_mul_of_pos_left fewer (show 0 < 3 * Δ by omega)
    nlinarith only [capacity, low, strict]

/-- Deleting every edge attains the minimum among all clean uniform repairs. -/
theorem minimum_edit_cost {n Δ : ℕ} (hn : 6 * Δ ≤ n) (G : Finset (Finset (Fin n)))
    (degree : PairDegreeAtMost G Δ) :
    IsLeast {c : ℕ | ∃ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 ∧
      W390Structure.Clean H ∧ editCost G H = c} G.card := by
  refine ⟨⟨∅, Finset.empty_subset _, W390LinearRepair.empty_clean n, by simp [editCost]⟩, ?_⟩
  rintro c ⟨H, hH, clean, rfl⟩
  exact card_le_edits hn G H degree hH clean.2

/-- Above the threshold the empty repair is the unique optimum. -/
theorem unique_empty_of_optimal {n Δ : ℕ} (hn : 6 * Δ < n) (G H : Finset (Finset (Fin n)))
    (degree : PairDegreeAtMost G Δ) (hH : H ⊆ Finset.univ.powersetCard 3)
    (no_single : ∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1)
    (budget : editCost G H ≤ G.card) : H = ∅ := by
  have capacity := retained_edge_bound G H degree hH no_single
  have old := Finset.card_sdiff_add_card_inter G H
  have repair_count := Finset.card_sdiff_add_card_inter H G
  rw [Finset.inter_comm H G] at repair_count
  change (G \ H).card + (H \ G).card ≤ G.card at budget
  have added : (H \ G).card ≤ (G ∩ H).card := by omega
  have none : (G ∩ H).card = 0 := by
    by_contra! pos
    have strict := Nat.mul_lt_mul_of_pos_right hn (show 0 < (G ∩ H).card by omega)
    have upper := Nat.mul_le_mul_left (3 * Δ) added
    nlinarith only [capacity, strict, upper]
  apply Finset.card_eq_zero.mp
  omega

end W390PairDegree
