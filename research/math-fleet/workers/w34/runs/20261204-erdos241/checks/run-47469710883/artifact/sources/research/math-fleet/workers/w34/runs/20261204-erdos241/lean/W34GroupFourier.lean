import Mathlib

/-!
# Character sums of indicator sets

Unnormalized finite character orthogonality gives the first spectral moment.
Applying it to an injectively parametrized sumset gives the mixed moment at
a frequency and its double.
-/

open scoped BigOperators ComplexConjugate

namespace W34GroupFourier

variable {G : Type*} [AddCommGroup G]

noncomputable def amplitude (A : Finset G) (χ : AddChar G ℂ) : ℂ :=
  ∑ a ∈ A, χ a

noncomputable def power (A : Finset G) (χ : AddChar G ℂ) : ℝ :=
  ‖amplitude A χ‖^2

theorem amplitude_zero (A : Finset G) :
    amplitude A 0 = (A.card : ℂ) := by
  simp [amplitude]

theorem power_zero (A : Finset G) :
    power A 0 = (A.card : ℝ)^2 := by
  simp [power, amplitude_zero]

theorem amplitude_norm_le [Fintype G] (A : Finset G) (χ : AddChar G ℂ) :
    ‖amplitude A χ‖ ≤ (A.card : ℝ) := by
  calc
    _ ≤ ∑ a ∈ A, ‖χ a‖ := norm_sum_le _ _
    _ = _ := by simp [χ.norm_apply]

theorem power_le [Fintype G] (A : Finset G) (χ : AddChar G ℂ) :
    power A χ ≤ (A.card : ℝ)^2 := by
  have h := amplitude_norm_le A χ
  have hn := norm_nonneg (amplitude A χ)
  have hm : 0 ≤ (A.card : ℝ) := by positivity
  unfold power
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hm hn)]

theorem power_as_character_sum [Fintype G] (A : Finset G) (χ : AddChar G ℂ) :
    (power A χ : ℂ) = ∑ p ∈ A ×ˢ A, χ (p.1-p.2) := by
  calc
    _ = amplitude A χ * conj (amplitude A χ) := by
      rw [power, pow_two, Complex.norm_mul_self_eq_normSq, Complex.mul_conj]
    _ = _ := by
      simp only [amplitude, map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_product,
        sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      exact Finset.sum_comm

theorem sum_power [Fintype G] (A : Finset G) :
    (∑ χ : AddChar G ℂ, power A χ) = (Fintype.card G : ℝ) * (A.card : ℝ) := by
  classical
  have hc : (∑ χ : AddChar G ℂ, (power A χ : ℂ)) =
      (Fintype.card G : ℂ) * (A.card : ℂ) := by
    calc
      _ = ∑ p ∈ A ×ˢ A, ∑ χ : AddChar G ℂ, χ (p.1-p.2) := by
        simp_rw [power_as_character_sum]
        exact Finset.sum_comm
      _ = ∑ a ∈ A, ∑ b ∈ A, if a=b then (Fintype.card G : ℂ) else 0 := by
        simp only [Finset.sum_product, AddChar.sum_apply_eq_ite, sub_eq_zero]
      _ = ∑ _a ∈ A, (Fintype.card G : ℂ) := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [ha]
      _ = _ := by simp [mul_comm]
  exact_mod_cast hc

def addDouble (p : G × G) : G := p.1+p.1+p.2

def doublePlusSet [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image addDouble

theorem amplitude_doublePlusSet [DecidableEq G] (A : Finset G)
    (hinj : Set.InjOn addDouble (↑(A ×ˢ A) : Set (G × G))) (χ : AddChar G ℂ) :
    amplitude (doublePlusSet A) χ = amplitude A (χ+χ) * amplitude A χ := by
  unfold amplitude doublePlusSet
  rw [Finset.sum_image hinj]
  simp only [Finset.sum_product, addDouble, AddChar.map_add_eq_mul, AddChar.add_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_power_times_double [Fintype G] [DecidableEq G] (A : Finset G)
    (hinj : Set.InjOn addDouble (↑(A ×ˢ A) : Set (G × G))) :
    (∑ χ : AddChar G ℂ, power A χ * power A (χ+χ)) =
      (Fintype.card G : ℝ) * (A.card : ℝ)^2 := by
  have hc : (doublePlusSet A).card = A.card*A.card := by
    rw [doublePlusSet, Finset.card_image_of_injOn hinj, Finset.card_product]
  calc
    _ = ∑ χ : AddChar G ℂ, power (doublePlusSet A) χ := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [power, power, power, amplitude_doublePlusSet A hinj, norm_mul]
      ring
    _ = _ := by
      rw [sum_power, hc]
      push_cast
      ring

end W34GroupFourier
