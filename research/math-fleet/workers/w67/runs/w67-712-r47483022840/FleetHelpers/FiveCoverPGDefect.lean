import Mathlib

/-! Arithmetic and overlap identities for the one-defect PG(2,3)
obstruction. The finite 12-pair search and residual row partition
are independent obligations, not assumed to be Lean-verified. -/
namespace FleetHelpers.FiveCoverPGDefect

open Finset

theorem overlap_increment {α : Type*} [DecidableEq α]
    (u e : Finset α) {n loss : ℕ}
    (h : loss + u.card = n) :
    loss + (u ∩ e).card + (u ∪ e).card = n + e.card := by
  have hcard := Finset.card_union_add_card_inter u e
  omega

theorem overlap_monotone {α : Type*} [DecidableEq α]
    (u v e : Finset α) (h : u ⊆ v) :
    (u ∩ e).card ≤ (v ∩ e).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hu, he⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨h hu, he⟩

theorem twelve_pairs_of_small_cover {e p u total : ℕ}
    (hcount : total = 51 + e + p)
    (hsmall : total ≤ 69)
    (he : 6 ≤ e)
    (hcover : 234 ≤ u + 4*e)
    (hunion : u ≤ 18*p) :
    e = 6 ∧ p = 12 ∧ 210 ≤ u := by
  omega

theorem seventy_of_defect {e p u total : ℕ}
    (hcount : total = 51 + e + p)
    (he : 6 ≤ e)
    (hcover : 234 ≤ u + 4*e)
    (hunion : u ≤ 18*p)
    (hstrict : p = 12 → u ≤ 209) :
    70 ≤ total := by
  by_contra h
  have hs : total ≤ 69 := by omega
  obtain ⟨_, hp, hu⟩ :=
    twelve_pairs_of_small_cover hcount hs he hcover hunion
  have hh := hstrict hp
  omega

end FleetHelpers.FiveCoverPGDefect
