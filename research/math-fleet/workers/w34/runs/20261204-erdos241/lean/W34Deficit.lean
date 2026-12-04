import Mathlib

open scoped BigOperators

namespace W34Deficit

variable {ι : Type*} [DecidableEq ι]

theorem deficit_sum_add_sum
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ x ∈ s, f x ≤ 2) :
    (∑ x ∈ s, (2 - f x)) + (∑ x ∈ s, f x) = 2 * s.card := by
  calc
    _ = ∑ x ∈ s, ((2 - f x) + f x) := by rw [Finset.sum_add_distrib]
    _ = ∑ _x ∈ s, 2 :=
      Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hf x hx))
    _ = _ := by simp [nsmul_eq_mul, Nat.mul_comm]

theorem all_two_of_full_sum
    (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, f x ≤ 2)
    (hsum : (∑ x ∈ s, f x) = 2 * s.card) :
    ∀ x ∈ s, f x = 2 := by
  have hdef : (∑ x ∈ s, (2 - f x)) = 0 := by
    have h := deficit_sum_add_sum s f hf
    omega
  intro x hx
  have hle : 2 - f x ≤ ∑ y ∈ s, (2 - f y) :=
    Finset.single_le_sum (fun y hy => Nat.zero_le (2 - f y)) hx
  have hfx := hf x hx
  omega

/-- Total deficit one has one exceptional value one and all others two. -/
theorem unit_deficit
    (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, f x ≤ 2)
    (hsum : (∑ x ∈ s, f x) + 1 = 2 * s.card) :
    ∃ a ∈ s, f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 2 := by
  let d : ι → ℕ := fun x => 2 - f x
  have hdSum : (∑ x ∈ s, d x) = 1 := by
    have h := deficit_sum_add_sum s f hf
    change (∑ x ∈ s, (2 - f x)) = 1
    omega
  obtain ⟨a, ha, hdaPos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (s := s) (f := d)
      (fun x hx => Nat.zero_le (d x))).mp (by omega)
  have hdaLe : d a ≤ ∑ x ∈ s, d x :=
    Finset.single_le_sum (fun x hx => Nat.zero_le (d x)) ha
  have hdaOne : d a = 1 := by omega
  have hfa : f a = 1 := by
    have hfaLe := hf a ha
    dsimp only [d] at hdaOne
    omega
  refine ⟨a, ha, hfa, ?_⟩
  intro b hb hba
  have htwo : d a + d b ≤ 1 := by
    calc
      d a + d b ≤ ∑ x ∈ s, d x :=
        Finset.add_le_sum (fun x hx => Nat.zero_le (d x)) ha hb (Ne.symm hba)
      _ = 1 := hdSum
  rw [hdaOne] at htwo
  have hfbLe := hf b hb
  dsimp only [d] at htwo
  omega

theorem moment_of_all_two
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ x ∈ s, f x = 2) :
    (∑ x ∈ s, (x : ℝ) * (f x : ℝ)) =
      2 * (∑ x ∈ s, (x : ℝ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp [hf x hx, mul_comm]

theorem moment_of_unit_deficit
    (s : Finset ℕ) (f : ℕ → ℕ)
    {a : ℕ} (ha : a ∈ s) (hfa : f a = 1)
    (hf : ∀ x ∈ s, x ≠ a → f x = 2) :
    (∑ x ∈ s, (x : ℝ) * (f x : ℝ)) =
      2 * (∑ x ∈ s, (x : ℝ)) - (a : ℝ) := by
  have hpoint :
      ∀ x ∈ s, (x : ℝ) * (f x : ℝ) =
        2 * (x : ℝ) - (if x = a then (a : ℝ) else 0) := by
    intro x hx
    by_cases hxa : x = a
    · subst x
      simp [hfa] <;> ring
    · simp [hf x hx hxa, hxa, mul_comm]
  have hdelta :
      (∑ x ∈ s, if x = a then (a : ℝ) else 0) = (a : ℝ) := by
    calc
      _ = (if a = a then (a : ℝ) else 0) :=
        Finset.sum_eq_single_of_mem a ha (fun b hb hba => by simp [hba])
      _ = _ := by simp
  calc
    _ = ∑ x ∈ s, (2 * (x : ℝ) - (if x = a then (a : ℝ) else 0)) :=
      Finset.sum_congr rfl hpoint
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdelta]

end W34Deficit
