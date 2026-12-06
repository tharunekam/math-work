import SmallSquareTables
import FirstEight

namespace W402.ShortCycleBound.DefectCount

open SimpleGraph
open Erdos64.SmallWitness

private theorem names_of_eight {V : Type} [Fintype V] (G : SimpleGraph V) (z : V)
    (eight : cycleGraph 8 ⊑ G) : ∃ f : ℕ → V,
    (∀ w, ∃ j < Fintype.card V, f j = w) ∧
    (∀ i < Fintype.card V, ∀ j < Fintype.card V, f i = f j → i = j) ∧ Holds G f ring8 := by
  obtain ⟨xs, distinct, size, all, edges⟩ := enumerate_cycle G z eight
  refine ⟨name xs z, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨j, room, point⟩ := index_of_mem xs z (all w)
    exact ⟨j, size ▸ room, point⟩
  · intro i hi j hj same
    have ri : i < xs.length := size.symm ▸ hi
    have rj : j < xs.length := size.symm ▸ hj
    have agree : xs.get ⟨i,ri⟩ = xs.get ⟨j,rj⟩ := by
      simpa only [name_at xs z ri, name_at xs z rj, List.get_eq_getElem] using same
    exact congrArg Fin.val (distinct.injective_get agree)
  · intro e member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    have room := List.mem_range.mp hi
    have adjacent : ∀ t : Fin 8, (cycleGraph 8).Adj t ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
      decide +kernel
    exact edges ⟨i,room⟩ ⟨(i+1)%8, Nat.mod_lt _ (by decide)⟩ (adjacent ⟨i,room⟩)

theorem one_mark_order {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : V)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ z → 3 ≤ G.degree v)
    (noFour : ¬ cycleGraph 4 ⊑ G) (eight : cycleGraph 8 ⊑ G) : 9 ≤ Fintype.card V := by
  by_contra! small
  have lower := contained_order eight
  have size : Fintype.card V = 8 := by omega
  obtain ⟨f, onto, injective, ring⟩ := names_of_eight G z eight
  rw [size] at onto injective
  obtain ⟨p, room, chosen⟩ := onto z
  apply noFour (labelled_eight ⟨p,room⟩ V G f onto injective ?_ ring)
  intro j hj
  change (if j = p then 2 else 3) ≤ G.degree (f j)
  by_cases same : j = p
  · rw [if_pos same]
    exact floor _
  · rw [if_neg same]
    exact ordinary _ (fun h => same (injective _ hj _ room (h.trans chosen.symm)))

theorem no_mark_order {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (floor : ∀ v, 3 ≤ G.degree v) (noFour : ¬ cycleGraph 4 ⊑ G)
    (eight : cycleGraph 8 ⊑ G) : 10 ≤ Fintype.card V := by
  obtain ⟨copy⟩ := eight
  let z := copy 0
  have lower := one_mark_order G z (fun v => (by decide : 2 ≤ 3).trans (floor v)) (fun v _ => floor v)
    noFour ⟨copy⟩
  by_contra! small
  have size : Fintype.card V = 9 := by omega
  obtain ⟨f, onto, injective, ring⟩ := names_of_eight G z ⟨copy⟩
  rw [size] at onto injective
  apply noFour (labelled_nine V G f onto injective ?_ ring)
  intro i hi
  simpa only [quota, if_neg (Nat.ne_of_lt hi)] using floor (f i)

end W402.ShortCycleBound.DefectCount

#print axioms W402.ShortCycleBound.DefectCount.one_mark_order
#print axioms W402.ShortCycleBound.DefectCount.no_mark_order
