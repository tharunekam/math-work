import FormalConjecturesUtil

/-! A Sidon difference identifies its full ordered pair of endpoints. A
transversal for Schur triples therefore bounds every edge-disjoint family of
triangles on the integer marks, even if two triangles have a vertex in common. -/

namespace W96SchurCover

def triangleEdges (x y z : ℕ) : Finset (ℕ × ℕ) :=
  {(y,x), (z,y), (z,x)}

theorem schur_transversal_bound {ι : Type*} (I : Finset ι) (A U C : Finset ℕ)
    (hA : IsSidon (A : Set ℕ)) (x y z : ι → ℕ)
    (hmarks : ∀ i ∈ I, x i ∈ A ∧ y i ∈ A ∧ z i ∈ A)
    (horder : ∀ i ∈ I, x i < y i ∧ y i < z i)
    (hgaps : ∀ i ∈ I, y i - x i ∈ U ∧ z i - y i ∈ U ∧ z i - x i ∈ U)
    (hedges : (I : Set ι).PairwiseDisjoint (fun i => triangleEdges (x i) (y i) (z i)))
    (hcover : ∀ u ∈ U, ∀ v ∈ U, u + v ∈ U → u ∈ C ∨ v ∈ C ∨ u + v ∈ C) :
    I.card ≤ C.card := by
  classical
  let edges (i : ι) := triangleEdges (x i) (y i) (z i)
  have covered (i : ι) (hi : i ∈ I) :
      ∃ p ∈ edges i, p.1 - p.2 ∈ C := by
    obtain ⟨hxy, hyz⟩ := horder i hi
    obtain ⟨hu, hv, hw⟩ := hgaps i hi
    have heq : y i - x i + (z i - y i) = z i - x i := by omega
    rw [← heq] at hw
    rcases hcover _ hu _ hv hw with h | h | h
    · exact ⟨(y i, x i), by simp [edges, triangleEdges], h⟩
    · exact ⟨(z i, y i), by simp [edges, triangleEdges], h⟩
    · exact ⟨(z i, x i), by simp [edges, triangleEdges], heq ▸ h⟩
  let edgeOf (i : ι) : ℕ × ℕ := if h : i ∈ I then Classical.choose (covered i h) else (0,0)
  have spec (i : ι) (hi : i ∈ I) :
      edgeOf i ∈ edges i ∧ (edgeOf i).1 - (edgeOf i).2 ∈ C := by
    simpa [edgeOf, hi] using Classical.choose_spec (covered i hi)
  have endpoints (i : ι) (hi : i ∈ I) :
      (edgeOf i).1 ∈ A ∧ (edgeOf i).2 ∈ A ∧ (edgeOf i).2 < (edgeOf i).1 := by
    obtain ⟨hx, hy, hz⟩ := hmarks i hi
    obtain ⟨hxy, hyz⟩ := horder i hi
    have h := (spec i hi).1
    simp only [edges, triangleEdges, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · rw [h]
      exact ⟨hy, hx, hxy⟩
    · rw [h]
      exact ⟨hz, hy, hyz⟩
    · rw [h]
      exact ⟨hz, hx, lt_trans hxy hyz⟩
  apply Finset.card_le_card_of_injOn (fun i : ι => (edgeOf i).1 - (edgeOf i).2)
  · intro i hi
    exact (spec i hi).2
  · intro i hi j hj hdiff
    obtain ⟨hia, hib, hiord⟩ := endpoints i hi
    obtain ⟨hja, hjb, hjord⟩ := endpoints j hj
    obtain ⟨hf, hs⟩ := Finset.IsSidon.eq_of_tsub hA hia hib hja hjb hiord hjord hdiff
    have he : edgeOf i = edgeOf j := Prod.ext hf hs
    by_contra hne
    exact Finset.disjoint_left.mp (hedges hi hj hne) (spec i hi).1 (he.symm ▸ (spec j hj).1)

end W96SchurCover
