import Mathlib

namespace W32SparseCore

open scoped BigOperators

theorem wedge_sum_comm {α β γ : Type*} (A : Finset α) (B : Finset β)
    (H : Finset γ) (u : α → γ → ℤ) (v : β → γ → ℤ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ h ∈ H, u a h * v b h) =
      ∑ h ∈ H, (∑ a ∈ A, u a h) * (∑ b ∈ B, v b h) := by
  calc
    _ = ∑ a ∈ A, ∑ h ∈ H, ∑ b ∈ B, u a h * v b h := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ h ∈ H, ∑ a ∈ A, ∑ b ∈ B, u a h * v b h :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]

theorem degree_budget (a b d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : a + b ≤ d) : 4 * a * b ≤ d^2 := by
  have hs : 0 ≤ d + a + b := by linarith
  nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr hd) hs]

theorem sum_degree_budget {α : Type*} (H : Finset α) (a b d : α → ℤ)
    (ha : ∀ h ∈ H, 0 ≤ a h) (hb : ∀ h ∈ H, 0 ≤ b h)
    (hd : ∀ h ∈ H, a h + b h ≤ d h) :
    (∑ h ∈ H, 4 * a h * b h) ≤ ∑ h ∈ H, (d h)^2 := by
  exact Finset.sum_le_sum fun h hh => degree_budget _ _ _ (ha h hh) (hb h hh) (hd h hh)

def en (a b : ℤ) : ℤ := a*a-a*b+b*b

def seedA : Finset (ℤ × ℤ) := {(-7, -5), (-7, -2), (-6, -6), (-6, -3), (-6, 0), (-5, -7), (-5, -4), (-5, -1), (-5, 2), (-4, -5), (-4, -2), (-4, 1), (-3, -6), (-3, -3), (-3, 0), (-3, 3), (-2, -7), (-2, -4), (-2, -1), (-2, 2), (-2, 5), (-1, -5), (-1, -2), (-1, 1), (-1, 4), (0, -6), (0, -3), (0, 3), (0, 6), (1, -4), (1, -1), (1, 2), (1, 5), (2, -5), (2, -2), (2, 1), (2, 4), (2, 7), (3, -3), (3, 0), (3, 3), (3, 6), (4, -1), (4, 2), (4, 5), (5, -2), (5, 1), (5, 4), (5, 7), (6, 0), (6, 3), (6, 6), (7, 2), (7, 5)}
def seedB : Finset (ℤ × ℤ) := {(-5, -5), (-5, -3), (-5, -2), (-5, 0), (-4, -4), (-4, -3), (-4, -1), (-4, 0), (-3, -5), (-3, -4), (-3, -2), (-3, -1), (-3, 1), (-3, 2), (-2, -5), (-2, -3), (-2, -2), (-2, 0), (-2, 1), (-2, 3), (-1, -4), (-1, -3), (-1, 2), (-1, 3), (0, -5), (0, -4), (0, -2), (0, 2), (0, 4), (0, 5), (1, -3), (1, -2), (1, 3), (1, 4), (2, -3), (2, -1), (2, 0), (2, 2), (2, 3), (2, 5), (3, -2), (3, -1), (3, 1), (3, 2), (3, 4), (3, 5), (4, 0), (4, 1), (4, 3), (4, 4), (5, 0), (5, 2), (5, 3), (5, 5)}
def seedPalette : Finset ℤ :=
    (seedA ×ˢ seedB).image fun p => en (p.1.1-p.2.1) (p.1.2-p.2.2)

theorem seedA_card : seedA.card = 54 := by decide
theorem seedB_card : seedB.card = 54 := by decide
theorem seed_disjoint : Disjoint seedA seedB := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem seed_palette_card : seedPalette.card = 27 := by decide

theorem seed_no_unit_ring :
    ((seedA ∪ seedB).filter fun p => en p.1 p.2 ≤ 1) = ∅ := by decide

end W32SparseCore
