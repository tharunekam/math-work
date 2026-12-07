import DegreeStar

/-! Place the two marks and the four-leaf high-degree star on seven fixed labels. -/

namespace W402.DegreeStar

open SimpleGraph W402.GrowthProgram

def star : Board := ⟨7, 0x4000010000040000100007800000000000⟩

private theorem star_edges : ∀ i j : Fin 22, adjacent star i.val j.val = true →
    (i.val = 2 ∧ 3 ≤ j.val ∧ j.val < 7) ∨ (j.val = 2 ∧ 3 ≤ i.val ∧ i.val < 7) := by
  decide +kernel

theorem place_four_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b center : V} (distinct : a ≠ b) (first : center ≠ a) (second : center ≠ b)
    (leaves : Finset V) (four : leaves.card = 4)
    (valid : ∀ leaf ∈ leaves, leaf ≠ a ∧ leaf ≠ b ∧ G.Adj center leaf ∧ G.degree leaf = 3) :
    Nonempty (Placement G.Adj a b star) := by
  classical
  have noA : a ∉ leaves := fun member => (valid a member).1 rfl
  have noB : b ∉ leaves := fun member => (valid b member).2.1 rfl
  have noCenter : center ∉ leaves := fun member => (valid center member).2.2.1.ne rfl
  let labels := a :: b :: center :: leaves.toList
  have length : labels.length = 7 := by simp [labels, four]
  have unique : labels.Nodup := by
    simp [labels, distinct, first.symm, second.symm, noA, noB, noCenter]
  let name (i : Nat) := (labels[i]?).getD a
  have pick (i : Nat) (bound : i < 7) :
      name i = labels.get ⟨i, by omega⟩ := by
    simp [name, List.getElem?_eq_getElem (by omega : i < labels.length)]
  have namedLeaf (k : Nat) (bound : k < 4) : name (k+3) ∈ leaves := by
    have inside : k < leaves.toList.length := by simpa [four] using bound
    change (leaves.toList[k]?).getD a ∈ leaves
    rw [List.getElem?_eq_getElem inside]
    exact Finset.mem_toList.mp (List.getElem_mem inside)
  refine ⟨⟨name, ?_, rfl, rfl, by decide, by decide, ?_⟩⟩
  · intro i j ix jx same
    change i < 7 at ix
    change j < 7 at jx
    have equal := unique.injective_get ((pick i ix).symm.trans (same.trans (pick j jx)))
    exact congrArg Fin.val equal
  · intro i j ix jx edge
    rcases star_edges ⟨i, ix⟩ ⟨j, jx⟩ edge with
      ⟨atCenter, lower, upper⟩ | ⟨atCenter, lower, upper⟩
    · change i = 2 at atCenter
      change 3 ≤ j at lower
      change j < 7 at upper
      subst i
      have chosen := namedLeaf (j-3) (by omega)
      rw [show j-3+3=j by omega] at chosen
      exact ⟨by decide, upper, (valid _ chosen).2.2.1⟩
    · change j = 2 at atCenter
      change 3 ≤ i at lower
      change i < 7 at upper
      subst j
      have chosen := namedLeaf (i-3) (by omega)
      rw [show i-3+3=i by omega] at chosen
      exact ⟨upper, by decide, (valid _ chosen).2.2.1.symm⟩

end W402.DegreeStar

#print axioms W402.DegreeStar.place_four_neighbors
