import Mathlib

/-! Finite rational expectation elimination and positive Horner evaluation
for the repeated-fibre excess-class probability calculation. -/

namespace FleetHelpers.OccupancyElimination

open scoped BigOperators

theorem eliminate {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℚ) (b : κ → ℚ) (f : ι → κ → ℚ) :
    (∑ i ∈ s, ∑ j ∈ t, (a i * b j) * f i j) =
      ∑ i ∈ s, a i * (∑ j ∈ t, b j * f i j) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem separate {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℚ) (b : κ → ℚ) :
    (∑ i ∈ s, ∑ j ∈ t, a i * b j) =
      (∑ i ∈ s, a i) * (∑ j ∈ t, b j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

theorem eliminate_irrelevant {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℚ) (b : κ → ℚ) (h : (∑ j ∈ t, b j) = 1) :
    (∑ i ∈ s, ∑ j ∈ t, a i * b j) = ∑ i ∈ s, a i := by
  rw [separate, h, mul_one]

def evalHorner (z : ℚ) : List ℚ → ℚ
  | [] => 0
  | a :: xs => a + z * evalHorner z xs

def evalPowers (z : ℚ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | a :: xs, n => a * z ^ n + evalPowers z xs (n + 1)

theorem powers_eq_horner (z : ℚ) (xs : List ℚ) (n : ℕ) :
    evalPowers z xs n = z ^ n * evalHorner z xs := by
  induction xs generalizing n with
  | nil => simp [evalPowers, evalHorner]
  | cons a xs ih =>
      simp only [evalPowers, evalHorner, ih, pow_succ]
      ring

theorem horner_nonneg (z : ℚ) (xs : List ℚ) (hz : 0 ≤ z)
    (ha : ∀ a ∈ xs, 0 ≤ a) : 0 ≤ evalHorner z xs := by
  induction xs with
  | nil => simp [evalHorner]
  | cons a xs ih =>
      have h0 : 0 ≤ a := ha a (by simp)
      have ht : ∀ b ∈ xs, 0 ≤ b := fun b hb => ha b (by simp [hb])
      simpa only [evalHorner] using add_nonneg h0 (mul_nonneg hz (ih ht))

theorem horner_mono_argument (x y : ℚ) (xs : List ℚ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (ha : ∀ a ∈ xs, 0 ≤ a) :
    evalHorner x xs ≤ evalHorner y xs := by
  induction xs with
  | nil => simp [evalHorner]
  | cons a xs ih =>
      have ht : ∀ b ∈ xs, 0 ≤ b := fun b hb => ha b (by simp [hb])
      have htail := ih ht
      have hnon := horner_nonneg x xs hx ht
      simp only [evalHorner]
      exact add_le_add (le_refl a) (mul_le_mul hxy htail hnon (hx.trans hxy))

end FleetHelpers.OccupancyElimination
