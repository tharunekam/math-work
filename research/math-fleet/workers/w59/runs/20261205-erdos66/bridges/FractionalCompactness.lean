import FiniteCompactness
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Finite fractional certificates with sublogarithmic rounding error. -/

open AdditiveCombinatorics Filter Finset
open scoped Topology

namespace Erdos66Certificates.Fractional

noncomputable def row (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ z ∈ HasAntidiagonal.antidiagonal n, p z.1 * p z.2

private noncomputable def bit (S : Finset ℕ) (i : ℕ) : ℝ := if i ∈ S then 1 else 0

private theorem bit_mem_unit (S : Finset ℕ) (i : ℕ) :
    0 ≤ bit S i ∧ bit S i ≤ 1 := by
  by_cases hi : i ∈ S <;> simp [bit, hi]

private theorem row_bit (S : Finset ℕ) (n : ℕ) :
    row (bit S) n = (sumRep (S : Set ℕ) n : ℝ) := by
  classical
  have eqn : (∑ z ∈ HasAntidiagonal.antidiagonal n,
      if z.1 ∈ S ∧ z.2 ∈ S then (1 : ℕ) else 0) = sumRep (S : Set ℕ) n := by
    simp [sumRep_def]
  calc
    _ = ∑ z ∈ HasAntidiagonal.antidiagonal n,
        ((if z.1 ∈ S ∧ z.2 ∈ S then (1 : ℕ) else 0) : ℝ) := by
      unfold row
      apply Finset.sum_congr rfl
      intro z _
      by_cases ha : z.1 ∈ S <;> by_cases hb : z.2 ∈ S <;> simp [bit, ha, hb]
    _ = ((∑ z ∈ HasAntidiagonal.antidiagonal n,
        if z.1 ∈ S ∧ z.2 ∈ S then (1 : ℕ) else 0) : ℝ) := by rw [Nat.cast_sum]
    _ = _ := congrArg (fun k : ℕ => (k : ℝ)) eqn

private theorem mul_error {a b u v : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    |a*b-u*v| ≤ |a-u| + |b-v| := by
  calc
    _ = |(a-u)*b + u*(b-v)| := by ring_nf
    _ ≤ |(a-u)*b| + |u*(b-v)| := abs_add_le _ _
    _ = |a-u|*b + u*|b-v| := by rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hu.1]
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
      (mul_le_of_le_one_left (abs_nonneg _) hu.2)

/-- A row of the ordinary ordered convolution is 2-Lipschitz in prefix ℓ¹. -/
theorem row_error (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (n : ℕ) :
    |row p n - row q n| ≤ 2 * ∑ i ∈ range (n+1), |p i-q i| := by
  let d := fun i => |p i-q i|
  have fst : (∑ z ∈ HasAntidiagonal.antidiagonal n, d z.1) =
      ∑ i ∈ range (n+1), d i :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun z => d z.1) n
  have snd : (∑ z ∈ HasAntidiagonal.antidiagonal n, d z.2) =
      ∑ z ∈ HasAntidiagonal.antidiagonal n, d z.1 :=
    Finset.Nat.sum_antidiagonal_swap (f := fun z => d z.1)
  unfold row
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ HasAntidiagonal.antidiagonal n, |p z.1*p z.2 - q z.1*q z.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ HasAntidiagonal.antidiagonal n, (d z.1 + d z.2) :=
      Finset.sum_le_sum fun z _ => mul_error (hp z.2) (hq z.1)
    _ = _ := by rw [Finset.sum_add_distrib, snd, fst, two_mul]

private noncomputable def rounded (p : ℕ → ℝ) (H : ℕ) : Finset ℕ := by
  classical
  exact (range (H+1)).filter fun i => (1 : ℝ)/2 ≤ p i

private theorem rounding_distance (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {H i : ℕ} (hi : i ≤ H) :
    |bit (rounded p H) i - p i| = min (p i) (1-p i) := by
  classical
  have hr : i ∈ range (H+1) := Finset.mem_range.mpr (by omega)
  by_cases hh : (1 : ℝ)/2 ≤ p i
  · have hm : i ∈ rounded p H := Finset.mem_filter.mpr ⟨hr, hh⟩
    rw [bit, if_pos hm, abs_of_nonneg (sub_nonneg.mpr (hp i).2), min_eq_right (by linarith)]
  · have hm : i ∉ rounded p H := fun h => hh (Finset.mem_filter.mp h).2
    rw [bit, if_neg hm, zero_sub, abs_neg, abs_of_nonneg (hp i).1, min_eq_left (by linarith)]

/-- The finite fractional points may vary with the horizon. Their approximation
error and twice their total prefix distance from Boolean coefficients must fit
a single sublogarithmic allowance. -/
theorem erdos66_of_fractional_certificates (c : ℝ) (hc : c ≠ 0) (e : ℕ → ℝ)
    (he : Tendsto (fun n : ℕ => e n / Real.log n) atTop (𝓝 0))
    (cert : ∀ H : ℕ, ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∀ n ≤ H, |row p n - c * Real.log n| +
        2 * ∑ i ∈ range (n+1), min (p i) (1-p i) ≤ e n) :
    type_of% @Erdos66.erdos_66 := by
  apply of_sublog_finite_certificates c hc e he
  intro H
  obtain ⟨p, hp, hrows⟩ := cert H
  refine ⟨rounded p H, Finset.filter_subset _ _, ?_⟩
  intro n hn
  have hprefix : (∑ i ∈ range (n+1), |bit (rounded p H) i - p i|) =
      ∑ i ∈ range (n+1), min (p i) (1-p i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact rounding_distance p hp ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn)
  have hround := row_error (bit (rounded p H)) p (bit_mem_unit _) hp n
  rw [hprefix, row_bit] at hround
  calc
    _ = |((sumRep (rounded p H : Set ℕ) n : ℝ) - row p n) +
        (row p n - c * Real.log n)| := by ring_nf
    _ ≤ |(sumRep (rounded p H : Set ℕ) n : ℝ) - row p n| + |row p n - c * Real.log n| :=
      abs_add_le _ _
    _ ≤ _ := by linarith only [hround, hrows n hn]

end Erdos66Certificates.Fractional

#print axioms Erdos66Certificates.Fractional.row_error
#print axioms Erdos66Certificates.Fractional.erdos66_of_fractional_certificates
