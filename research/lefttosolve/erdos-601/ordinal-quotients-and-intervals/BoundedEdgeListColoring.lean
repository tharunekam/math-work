import SmallClosedSets
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Zorn

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- Bounded endpoint lists give a coloring from any palette strictly larger
than the common infinite list bound. -/
theorem coloring_of_bounded_edge_lists {I C : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (palette : κ < #C) (H : SimpleGraph I) (T : I → Set I)
    (small : ∀ i, #(T i) ≤ κ) (cover : ∀ i j, H.Adj i j → j ∈ T i ∨ i ∈ T j) :
    ∃ c : I → C, ∀ i j, H.Adj i j → c i ≠ c j := by
  classical
  let agree (p q : I × C) := (p.1 = q.1 → p.2 = q.2) ∧ (H.Adj p.1 q.1 → p.2 ≠ q.2)
  have refl (p : I × C) : agree p p := ⟨fun _ => rfl,fun h => (h.ne rfl).elim⟩
  have sym {p q : I × C} (h : agree p q) : agree q p :=
    ⟨fun eq => (h.1 eq.symm).symm,fun adj => (h.2 adj.symm).symm⟩
  let ok (P : Set (I × C)) := P.Pairwise agree ∧
    ∀ p ∈ P, ∀ j ∈ T p.1, ∃ c, (j,c) ∈ P
  obtain ⟨P,good,maximal⟩ := zorn_subset {P | ok P} (by
    intro D allow chain
    refine ⟨⋃₀ D,⟨(pairwise_sUnion chain.directedOn).mpr (fun p hp => (allow hp).1),?_⟩,
      fun p hp => subset_sUnion_of_mem hp⟩
    intro p hp j hj
    obtain ⟨A,hA,pa⟩ := mem_sUnion.mp hp
    obtain ⟨c,hc⟩ := (allow hA).2 p pa j hj
    exact ⟨c,mem_sUnion.mpr ⟨A,hA,hc⟩⟩)
  have old {p q : I × C} (hp : p ∈ P) (hq : q ∈ P) : agree p q := by
    by_cases eq : p = q
    · exact eq ▸ refl p
    · exact good.1 hp hq eq
  let D : Set I := {i | ∃ c, (i,c) ∈ P}
  have oldD {p : I × C} (hp : p ∈ P) : p.1 ∈ D := ⟨p.2,hp⟩
  have closedD {i : I} (hi : i ∈ D) : T i ⊆ D := by
    obtain ⟨c,hc⟩ := hi
    exact good.2 (i,c) hc
  have filled : ∀ x, x ∈ D := by
    intro x
    by_contra missing
    obtain ⟨B,xb,bs,closedB⟩ := small_forward_closed_envelope infinite T small x
    let N := B \ D
    let F := Prod.snd '' {p : I × C | p ∈ P ∧ p.1 ∈ B}
    have fs : #F ≤ κ := by
      let A := {p : I × C | p ∈ P ∧ p.1 ∈ B}
      let e : A ↪ B := ⟨fun p => ⟨p.val.1,p.property.2⟩,by
        intro p q eq
        have xy := congrArg (fun i : B => i.val) eq
        exact Subtype.ext (Prod.ext xy ((old p.property.1 q.property.1).1 xy))⟩
      exact Cardinal.mk_image_le.trans (((Cardinal.le_def _ _).2 ⟨e⟩).trans bs)
    obtain ⟨e⟩ := embed_outside_small_palette infinite
      ((Cardinal.mk_le_mk_of_subset (show N ⊆ B from fun _ h => h.1)).trans bs) palette F fs
    let tag (n : N) : I × C := (n.val,(e n).val)
    let Q := P ∪ Set.range tag
    have mix {p : I × C} (hp : p ∈ P) (n : N) : agree p (tag n) := by
      have pd := oldD hp
      constructor
      · intro eq
        change p.1 = n.val at eq
        exact (n.property.2 (eq ▸ pd)).elim
      · intro edge eq
        have inside : p.1 ∈ B := by
          rcases cover p.1 n.val edge with toNew | toOld
          · exact (n.property.2 (closedD pd toNew)).elim
          · exact closedB n.val n.property.1 toOld
        exact (e n).property ⟨p,⟨hp,inside⟩,eq⟩
    have enlarged : ok Q := by
      constructor
      · intro p hp q hq _
        rcases hp with hp | ⟨n,rfl⟩ <;> rcases hq with hq | ⟨m,rfl⟩
        · exact old hp hq
        · exact mix hp m
        · exact sym (mix hq n)
        · constructor
          · intro eq
            exact congrArg (fun k : N => (e k).val) (Subtype.ext eq)
          · intro edge eq
            exact edge.ne (congrArg Subtype.val (e.injective (Subtype.ext eq)))
      · intro p hp j hj
        rcases hp with hp | ⟨n,rfl⟩
        · obtain ⟨c,hc⟩ := good.2 p hp j hj
          exact ⟨c,Or.inl hc⟩
        · by_cases h : j ∈ D
          · obtain ⟨c,hc⟩ := h
            exact ⟨c,Or.inl hc⟩
          · let m : N := ⟨j,closedB n.val n.property.1 hj,h⟩
            exact ⟨(e m).val,Or.inr ⟨m,rfl⟩⟩
    let n : N := ⟨x,xb,missing⟩
    have back : Q ⊆ P := maximal enlarged (fun _ hp => Or.inl hp)
    exact missing (oldD (back (show tag n ∈ Q from Or.inr ⟨n,rfl⟩)))
  choose c picked using filled
  exact ⟨c,fun i j edge => (old (picked i) (picked j)).2 edge⟩

end OrdinalRay

#print axioms OrdinalRay.coloring_of_bounded_edge_lists
