import OrderDefinition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card

/-! A kernel-checkable certificate for an exact regular graph order. -/

namespace W68RegularOrder

open SimpleGraph Finset

/-- The rows have the given size, form a simple undirected graph, and
every pair of distinct rows intersects in at most one vertex. -/
def ValidRows {n : ℕ} (k : ℕ) (rows : Fin n → Finset (Fin n)) : Prop :=
  (∀ v, v ∉ rows v) ∧ (∀ v w, w ∈ rows v → v ∈ rows w) ∧
    (∀ v, (rows v).card = k) ∧
    (∀ v w, v ≠ w → ((rows v) ∩ (rows w)).card ≤ 1)

/-- Intersections of adjacency rows detect non-induced four-cycles. -/
theorem hasOrder_of_validRows {k n : ℕ} (rows : Fin n → Finset (Fin n))
    (h : ValidRows k rows) : HasOrder k n := by
  obtain ⟨hirr, hsymm, hcard, hpair⟩ := h
  let G : SimpleGraph (Fin n) :=
    { Adj := fun v w => w ∈ rows v
      symm := ⟨fun v w => hsymm v w⟩
      loopless := ⟨hirr⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro _ v
    have heq : G.neighborFinset v = rows v := by
      ext w
      exact G.mem_neighborFinset v w
    rw [← G.card_neighborFinset_eq_degree, heq, hcard]
  · rintro ⟨f⟩
    have h02 : f (0 : Fin 4) ≠ f 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
    have h1 : f (1 : Fin 4) ∈ (rows (f 0)) ∩ (rows (f 2)) := by
      apply Finset.mem_inter.mpr
      exact ⟨f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1),
        f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 1)⟩
    have h3 : f (3 : Fin 4) ∈ (rows (f 0)) ∩ (rows (f 2)) := by
      apply Finset.mem_inter.mpr
      exact ⟨f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3),
        f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)⟩
    have heq := (Finset.card_le_one.mp (hpair _ _ h02)) _ h1 _ h3
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective heq)

end W68RegularOrder
