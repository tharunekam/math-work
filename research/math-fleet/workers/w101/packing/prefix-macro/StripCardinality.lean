import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OblongPacking

open scoped BigOperators

/-- The ordered-pair sum of squared gaps is twice the unnormalized variance. -/
private theorem ordered_gap_identity {α : Type*} (K : Finset α) (u : α → ℤ) :
    (∑ x ∈ K, ∑ y ∈ K, (u x - u y) ^ 2) =
      2 * ((K.card : ℤ) * (∑ x ∈ K, (u x) ^ 2) - (∑ x ∈ K, u x) ^ 2) := by
  have row (x : α) : (∑ y ∈ K, (u x - u y) ^ 2) =
      (K.card : ℤ) * (u x) ^ 2 - (2 * u x) * (∑ y ∈ K, u y) +
      (∑ y ∈ K, (u y) ^ 2) := by
    calc
      _ = ∑ y ∈ K, ((u x) ^ 2 - (2 * u x) * u y + (u y) ^ 2) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Distinct integer labels give distinct odd numbers at distance at least two. -/
private theorem odd_gap_lower (K : Finset ℕ) :
    4 * (K.card : ℤ) * ((K.card : ℤ) - 1) ≤
      ∑ x ∈ K, ∑ y ∈ K, ((2 * (x : ℤ) + 1) - (2 * (y : ℤ) + 1)) ^ 2 := by
  calc
    _ = ∑ _x ∈ K, (4 * (K.card : ℤ) - 4) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ = ∑ x ∈ K, ∑ y ∈ K, ((4 : ℤ) - (if y = x then 4 else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_sub_distrib]
      simp [hx, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases h : y = x
      · simp [h]
      · have hne : (x : ℤ) ≠ (y : ℤ) := by exact_mod_cast (Ne.symm h)
        have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        have hs : (1 : ℤ) ≤ ((x : ℤ) - (y : ℤ)) ^ 2 := by omega
        simp only [if_neg h, sub_zero]
        nlinarith

/-- A strip macro whose distinct oblong labels obey the three moment
identities has at most two labels. Positivity of the labels is unnecessary. -/
theorem strip_card_le_two (K : Finset ℕ) (r S : ℕ)
    (count : K.card = r ^ 2)
    (perimeter : (∑ k ∈ K, (2 * k + 1)) = 2 * r * S)
    (area : (∑ k ∈ K, k * (k + 1)) = S ^ 2) :
    K.card ≤ 2 := by
  let u (k : ℕ) : ℤ := 2 * (k : ℤ) + 1
  have hc : (K.card : ℤ) = (r : ℤ) ^ 2 := by exact_mod_cast count
  have hsum : (∑ k ∈ K, u k) = 2 * (r : ℤ) * (S : ℤ) := by
    dsimp [u]
    exact_mod_cast perimeter
  have ha : (∑ k ∈ K, (k : ℤ) * ((k : ℤ) + 1)) = (S : ℤ) ^ 2 := by
    exact_mod_cast area
  have hsq : (∑ k ∈ K, (u k) ^ 2) = 4 * (S : ℤ) ^ 2 + (K.card : ℤ) := by
    calc
      _ = ∑ k ∈ K, (4 * ((k : ℤ) * ((k : ℤ) + 1)) + 1) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [u]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha]; simp
  have variance : (K.card : ℤ) * (∑ k ∈ K, (u k) ^ 2) - (∑ k ∈ K, u k) ^ 2 =
      (K.card : ℤ) ^ 2 := by
    rw [hsq, hsum, hc]
    ring
  have gap := odd_gap_lower K
  change 4 * (K.card : ℤ) * ((K.card : ℤ) - 1) ≤
    ∑ x ∈ K, ∑ y ∈ K, (u x - u y) ^ 2 at gap
  rw [ordered_gap_identity, variance] at gap
  by_contra! h
  have hcard : (2 : ℤ) < (K.card : ℤ) := by exact_mod_cast h
  have positive : 0 < (K.card : ℤ) * ((K.card : ℤ) - 2) := mul_pos (by omega) (by omega)
  nlinarith

/-- With integral side parameters even a singleton is excluded: its odd
perimeter contribution cannot equal twice an integer. -/
theorem strip_labels_empty (K : Finset ℕ) (r S : ℕ)
    (count : K.card = r ^ 2)
    (perimeter : (∑ k ∈ K, (2 * k + 1)) = 2 * r * S)
    (area : (∑ k ∈ K, k * (k + 1)) = S ^ 2) :
    K = ∅ := by
  have small := strip_card_le_two K r S count perimeter area
  have hr : r ≤ 1 := by
    by_contra! h
    have four : 4 ≤ K.card := by
      calc
        4 = 2 * 2 := rfl
        _ ≤ r * r := Nat.mul_le_mul h h
        _ = r ^ 2 := (pow_two r).symm
        _ = K.card := count.symm
    omega
  apply Finset.card_eq_zero.mp
  rcases (show r = 0 ∨ r = 1 by omega) with hr | hr
  · simpa [hr] using count
  · have one : K.card = 1 := by simpa [hr] using count
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp one
    have parity : 2 * k + 1 = 2 * S := by simpa [hr] using perimeter
    omega

end OblongPacking
