import FixedRing
import CycleEnumeration

namespace W402.FixedRing

open SimpleGraph ShortCycleBound

/-- List every vertex, with a distinguished cycle occupying the initial positions. -/
theorem named_cycle {V : Type*} [Fintype V] (G : SimpleGraph V) (z : V)
    (cycle : cycleGraph 16 ⊑ G) : ∃ f : ℕ → V,
    (∀ w, ∃ j < Fintype.card V, f j = w) ∧
    (∀ i < Fintype.card V, ∀ j < Fintype.card V, f i = f j → i = j) ∧
    Holds G f (consecutive 16) := by
  obtain ⟨xs, distinct, size, all, edges⟩ := enumerate_cycle G z cycle
  refine ⟨name xs z, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨j, room, value⟩ := index_of_mem xs z (all w)
    exact ⟨j,size ▸ room,value⟩
  · intro i hi j hj same
    have ri : i < xs.length := size.symm ▸ hi
    have rj : j < xs.length := size.symm ▸ hj
    have identical : xs.get ⟨i,ri⟩ = xs.get ⟨j,rj⟩ := by
      simpa only [name_at xs z ri, name_at xs z rj, List.get_eq_getElem] using same
    exact congrArg Fin.val (distinct.injective_get identical)
  · intro e he
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp he
    have room := List.mem_range.mp inside
    have successive : ∀ t : Fin 16, (cycleGraph 16).Adj t ⟨(t.val+1)%16,Nat.mod_lt _ (by decide)⟩ := by
      decide +kernel
    exact edges ⟨i,room⟩ ⟨(i+1)%16,Nat.mod_lt _ (by decide)⟩ (successive ⟨i,room⟩)

end W402.FixedRing

#print axioms W402.FixedRing.named_cycle
