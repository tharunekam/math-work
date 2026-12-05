import RootAndDefects
import CycleWitness

namespace W402

open SimpleGraph

/-- A degree-two vertex and its neighbors exclude at most three centers. -/
theorem good_center {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 7 ≤ Fintype.card V) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    ∃ r, 3 ≤ G.degree r ∧ ∀ v, G.Adj r v → 3 ≤ G.degree v := by
  classical
  obtain ⟨a,b,_,other⟩ := mark_two G M (by omega) few ordinary
  let region (v : V) : Finset V :=
    if G.degree v = 2 then insert v (G.neighborFinset v) else ∅
  have small (v : V) : (region v).card ≤ 3 := by
    by_cases two : G.degree v = 2
    · have lr := Finset.card_insert_le v (G.neighborFinset v)
      simpa [region,two] using lr
    · simp [region,two]
  let excluded := region a ∪ region b
  have limit : excluded.card ≤ 6 :=
    (Finset.card_union_le (region a) (region b)).trans (Nat.add_le_add (small a) (small b))
  have room : excluded.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨r,_,outside⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  have close (v : V) (two : G.degree v = 2) (isNear : r = v ∨ G.Adj r v) : r ∈ region v := by
    rw [show region v = insert v (G.neighborFinset v) by simp [region,two]]
    rcases isNear with eq | adj
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v r).mpr adj.symm)
  have high (v : V) (nearby : r = v ∨ G.Adj r v) : 3 ≤ G.degree v := by
    by_contra! low
    have two : G.degree v = 2 := by have := floor v; omega
    by_cases va : v = a
    · subst v
      exact outside (Finset.mem_union.mpr (Or.inl (close a two nearby)))
    by_cases vb : v = b
    · subst v
      exact outside (Finset.mem_union.mpr (Or.inr (close b two nearby)))
    exact (Nat.not_lt_of_ge (other v va vb)) low
  exact ⟨r, high r (Or.inl rfl), fun v adj => high v (Or.inr adj)⟩

/-- Each ordinary child has two distinct neighbors beyond the root. -/
theorem child_pair {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r a : V} (adj : G.Adj r a) (high : 3 ≤ G.degree a) :
    ∃ u v, u ≠ v ∧ u ≠ r ∧ v ≠ r ∧ G.Adj a u ∧ G.Adj a v := by
  classical
  let rest := (G.neighborFinset a).erase r
  have size : 2 ≤ rest.card := by
    rw [show rest = (G.neighborFinset a).erase r from rfl,
      Finset.card_erase_of_mem ((G.mem_neighborFinset a r).mpr adj.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨P,sub,card⟩ := Finset.exists_subset_card_eq size
  obtain ⟨u,v,diff,eq⟩ := Finset.card_eq_two.mp card
  have fromP (x : V) (hx : x ∈ ({u,v} : Finset V)) : x ≠ r ∧ G.Adj a x := by
    have mem := sub (eq.symm ▸ hx)
    obtain ⟨ne,edge⟩ := Finset.mem_erase.mp mem
    exact ⟨ne,(G.mem_neighborFinset a x).mp edge⟩
  have hu := fromP u (by simp)
  have hv := fromP v (by simp)
  exact ⟨u,v,diff,hu.1,hv.1,hu.2,hv.2⟩

/-- Distinct children have disjoint sets of grandchildren in a square-free graph. -/
theorem disjoint_children {V : Type*} {G : SimpleGraph V} (unique : UniqueCommon G)
    {r a b u v : V} (ab : a ≠ b) (ra : G.Adj r a) (rb : G.Adj r b)
    (au : G.Adj a u) (bv : G.Adj b v) (ur : u ≠ r) : u ≠ v := by
  rintro rfl
  exact ur (unique ab au bv ra.symm rb.symm)

/-- Among three chosen children there can be at most one edge. -/
theorem no_adjacent_siblings {V : Type*} {G : SimpleGraph V} (unique : UniqueCommon G)
    {r a b c : V} (bc : b ≠ c) (ra : G.Adj r a) (rb : G.Adj r b) (rc : G.Adj r c)
    (ab : G.Adj a b) (ac : G.Adj a c) : False :=
  ra.ne (unique bc rb.symm rc.symm ab.symm ac.symm)

end W402
