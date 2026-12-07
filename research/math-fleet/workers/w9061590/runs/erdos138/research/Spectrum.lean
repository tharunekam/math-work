import Mathlib

/-!
Translated difference weights in a finite cyclic group. Character orthogonality and the
squared-modulus expansion follow the argument of @Williamnowak for the R1 Fourier
inverse inequality. The translation and the two finite-set identities below are used to
localize the two variables of the progression count proposed by @Katsurado.
-/

namespace OMA.E138Counting

open Finset ComplexConjugate

variable {P : ℕ} [NeZero P]

private lemma char_orth (b : ZMod P) :
    ∑ ξ : ZMod P, ZMod.stdAddChar (N := P) (ξ * b) =
      if b = 0 then (P : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar P)]
  split_ifs <;> simp [ZMod.card]

/-- Number of ordered differences that land on a specified translate. -/
noncomputable def differenceCount (S : Finset (ZMod P)) (c x : ZMod P) : ℕ :=
  ∑ a ∈ S, ∑ b ∈ S, if x = c + b - a then 1 else 0

/-- The nonnegative Fourier weights of an unnormalized finite-set difference measure. -/
noncomputable def spectralEnergy (S : Finset (ZMod P)) (ξ : ZMod P) : ℝ :=
  ‖∑ a ∈ S, ZMod.stdAddChar (N := P) (a * ξ)‖ ^ 2

private lemma energy_times_character (S : Finset (ZMod P)) (c x ξ : ZMod P) :
    (spectralEnergy S ξ : ℂ) * ZMod.stdAddChar (N := P) ((x - c) * ξ) =
      ∑ a ∈ S, ∑ b ∈ S, ZMod.stdAddChar (N := P) (ξ * (a - b + (x - c))) := by
  classical
  unfold spectralEnergy
  push_cast
  rw [← Complex.mul_conj']
  simp_rw [map_sum, sum_mul, mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [sum_mul]
  apply sum_congr rfl
  intro b hb
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Fourier inversion for a translated finite-set difference weight. -/
theorem translated_difference_synthesis (S : Finset (ZMod P)) (c x : ZMod P) :
    ∑ ξ : ZMod P, (spectralEnergy S ξ : ℂ) * ZMod.stdAddChar (N := P) ((x - c) * ξ) =
      (P : ℂ) * differenceCount S c x := by
  classical
  simp_rw [energy_times_character]
  rw [sum_comm]
  unfold differenceCount
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [char_orth]
  by_cases h : x = c + b - a
  · have hz : a - b + (x - c) = 0 := by rw [h]; ring
    rw [if_pos hz]
    simp [h]
  · have hz : a - b + (x - c) ≠ 0 := by
      intro e
      apply h
      linear_combination e
    rw [if_neg hz]
    simp [h]

omit [NeZero P] in
theorem difference_at_center (S : Finset (ZMod P)) (c : ZMod P) :
    differenceCount S c c = S.card := by
  classical
  unfold differenceCount
  have diff (a b : ZMod P) : c = c + b - a ↔ b = a := by
    constructor <;> intro h
    · linear_combination -h
    · rw [h]; ring
  simp_rw [diff]
  simp

/-- Exact total Fourier mass, including all frequencies. -/
theorem spectral_mass (S : Finset (ZMod P)) :
    ∑ ξ : ZMod P, spectralEnergy S ξ = (P : ℝ) * S.card := by
  apply Complex.ofReal_injective
  push_cast
  simpa [difference_at_center] using translated_difference_synthesis S 0 0

end OMA.E138Counting
