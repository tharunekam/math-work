import DegreeGrowth

namespace W402

open SimpleGraph

/-- A graph in the finite case has an ordinary center and three distinct neighbors. -/
theorem root_star {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (few : M.card ≤ 2)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    ∃ r a b c : V, r ∉ M ∧ [r, a, b, c].Nodup ∧ G.Adj r a ∧ G.Adj r b ∧ G.Adj r c := by
  classical
  have existsRoot : ∃ r : V, r ∉ M := by
    by_contra! all
    have sub : (Finset.univ : Finset V) ⊆ M := fun v _ => all v
    have count := Finset.card_le_card sub
    rw [Finset.card_univ] at count
    omega
  obtain ⟨r, outside⟩ := existsRoot
  have enough : 3 ≤ (G.neighborFinset r).card := by
    simpa using ordinary r outside
  obtain ⟨S, sub, hn⟩ := Finset.exists_subset_card_eq enough
  obtain ⟨a, b, c, ab, ac, bc, eq⟩ := Finset.card_eq_three.mp hn
  have edge (x : V) (hx : x ∈ ({a, b, c} : Finset V)) : G.Adj r x :=
    (G.mem_neighborFinset r x).mp (sub (eq.symm ▸ hx))
  have ra := edge a (by simp)
  have rb := edge b (by simp)
  have rc := edge c (by simp)
  exact ⟨r, a, b, c, outside, by simp [ra.ne, rb.ne, rc.ne, ab, ac, bc], ra, rb, rc⟩

/-- A deficient pivot either has three available neighbors or is a new degree-two
vertex.  It can only be the first or second such vertex. -/
theorem classify_vertex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M K : Finset V) (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) (fixed : ∀ v ∈ K, G.degree v = 2)
    (v : V) (newPoint : v ∉ K) :
    3 ≤ G.degree v ∨ (G.degree v = 2 ∧ K.card < 2) := by
  classical
  by_cases large : 3 ≤ G.degree v
  · exact Or.inl large
  · have low := floor v
    have two : G.degree v = 2 := by omega
    have marked (w : V) (hw : G.degree w = 2) : w ∈ M := by
      by_contra absent
      have := ordinary w absent
      omega
    have sub : insert v K ⊆ M := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | previous
      · exact marked _ two
      · exact marked _ (fixed w previous)
    have room := (Finset.card_le_card sub).trans few
    rw [Finset.card_insert_of_notMem newPoint] at room
    exact Or.inr ⟨two, by omega⟩

end W402
