import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

/-! Truncating a cyclic occupancy profile to a smaller edge while keeping all required prefixes. -/

namespace FleetHelpers.NestedSelection

open Finset

/-- In a nested chain with at least t+2 available vertices by step t,
one may select exactly d+2 vertices while retaining every earlier lower bound. -/
theorem select {α : Type*} [DecidableEq α] (A : ℕ → Finset α) (nested : Monotone A) (d : ℕ)
    (enough : ∀ t ≤ d, t+2 ≤ (A t).card) :
    ∃ E ⊆ A d, E.card = d+2 ∧ ∀ t ≤ d, t+2 ≤ (E ∩ A t).card := by
  induction d with
  | zero =>
    obtain ⟨E,he⟩ := powersetCard_nonempty.mpr (enough 0 (by omega))
    obtain ⟨inside,sz⟩ := mem_powersetCard.mp he
    refine ⟨E,inside,sz,?_⟩
    intro t ht
    have t0 : t = 0 := by omega
    subst t
    rw [inter_eq_left.mpr inside,sz]
  | succ d ih =>
    obtain ⟨E,hE,card,hprefix⟩ := ih (fun t ht => enough t (Nat.le_succ_of_le ht))
    have sub : E ⊆ A (d+1) := hE.trans (nested (Nat.le_succ d))
    have step := enough (d+1) (by omega)
    obtain ⟨x,hx,hnew⟩ : ∃ x ∈ A (d+1), x ∉ E := by
      by_contra! old
      have le := card_le_card (show A (d+1) ⊆ E from old)
      omega
    have newSub : insert x E ⊆ A (d+1) := insert_subset hx sub
    have size : (insert x E).card = (d+1)+2 := by rw [card_insert_of_notMem hnew,card]; omega
    refine ⟨insert x E, newSub, size, ?_⟩
    intro t ht
    rcases lt_or_eq_of_le ht with lt | eq
    · have inc : E ∩ A t ⊆ insert x E ∩ A t :=
        fun y hy => mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩
      exact (hprefix t (by omega)).trans (card_le_card inc)
    · subst t
      rw [inter_eq_left.mpr newSub,size]

end FleetHelpers.NestedSelection
