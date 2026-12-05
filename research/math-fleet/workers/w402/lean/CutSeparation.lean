import BridgeReduction

namespace W402

open SimpleGraph

/-- If deleting a common neighbor disconnects the two marks, the component
of the first mark is a proper side with just one possible interior defect. -/
theorem separated_marks_reduce {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b v : V} (av : G.Adj a v) (vb : G.Adj v b)
    (separate : ¬ (G.induce {z | z ≠ v}).Reachable ⟨b,vb.ne.symm⟩ ⟨a,av.ne⟩)
    (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (S : Finset X), 3 ≤ Fintype.card X → Fintype.card X < Fintype.card V →
      S.card ≤ 2 → (∀ x, 2 ≤ H.degree x) → (∀ x ∉ S, 3 ≤ H.degree x) → Dyadic H) :
    Dyadic G := by
  classical
  let rest : Set V := {z | z ≠ v}
  let H := G.induce rest
  let a' : rest := ⟨a,av.ne⟩
  let b' : rest := ⟨b,vb.ne.symm⟩
  let C := H.connectedComponentMk a'
  let s : Set V := {z | ∃ h : z ≠ v, (⟨z,h⟩ : rest) ∈ C.supp}
  have rootMem : a' ∈ C.supp := (C.mem_supp_iff a').mpr rfl
  have middleOutside : v ∉ s := fun ⟨h,_⟩ => h rfl
  have rightOutside : b ∉ s := by
    rintro ⟨h,hb⟩
    exact separate (C.reachable_of_mem_supp (show b' ∈ C.supp from hb) rootMem)
  have leftInside : a ∈ s := ⟨av.ne,rootMem⟩
  have closed (x : s) (y : V) (adj : G.Adj x.val y) (away : y ∉ s) : y = v := by
    by_contra neq
    obtain ⟨h,hx⟩ := x.property
    have e : H.Adj (⟨x.val,h⟩ : rest) ⟨y,neq⟩ := adj
    exact away ⟨neq,C.mem_supp_of_adj_mem_supp hx e⟩
  let M : Finset V := {a,b}
  have marks : (M.filter fun z => z ∈ s).card ≤ 1 := by
    have incl : M.filter (fun z => z ∈ s) ⊆ {a} := by
      intro z hz
      obtain ⟨zm,zs⟩ := Finset.mem_filter.mp hz
      have eq : z = a ∨ z = b := by simpa [M] using zm
      exact Finset.mem_singleton.mpr (eq.resolve_right (fun zb => rightOutside (zb ▸ zs)))
    simpa only [Finset.card_singleton] using Finset.card_le_card incl
  apply cut_side_reduce G M s v b middleOutside rightOutside vb.ne.symm closed
    ⟨⟨a,leftInside⟩,av.symm⟩ marks floor _ smaller
  intro z h
  have outside : z ≠ a ∧ z ≠ b := by simpa [M] using h
  exact ordinary z outside.1 outside.2

end W402
