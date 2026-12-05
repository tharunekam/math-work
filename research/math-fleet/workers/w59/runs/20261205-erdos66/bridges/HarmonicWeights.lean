import Mathlib
import Mathlib.NumberTheory.Harmonic.Defs

/-! A decreasing rational square root of the shifted harmonic sequence.
This module establishes the probability bounds without analytic power series. -/

open Finset

namespace Erdos66Certificates.HarmonicWeights

def total (a : ℕ → ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, a i

def convolution (a b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ z ∈ HasAntidiagonal.antidiagonal n, a z.1 * b z.2

private theorem total_head (a : ℕ → ℚ) (n : ℕ) :
    total a (n+1) = total (fun i => a (i+1)) n + a 0 :=
  Finset.sum_range_succ' a n

theorem total_last (a : ℕ → ℚ) (n : ℕ) : total a (n+1) = total a n + a n :=
  Finset.sum_range_succ a n

private theorem total_convolution_succ (a b : ℕ → ℚ) (n : ℕ) :
    total (convolution a b) (n+1) =
      a 0 * total b (n+1) + total (convolution (fun i => a (i+1)) b) n := by
  have step (j : ℕ) : convolution a b (j+1) =
      a 0*b (j+1) + convolution (fun i => a (i+1)) b j :=
    Finset.Nat.sum_antidiagonal_succ
  have base : convolution a b 0 = a 0 * b 0 := by simp [convolution]
  rw [total_head, total_head b n, base]
  unfold total
  simp_rw [step]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The triangular partial convolution sum is bounded by the sum over the
whole square of possible coordinates. -/
theorem triangle_bound (a b : ℕ → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    total (convolution a b) n ≤ total a n * total b n := by
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    have hpos : 0 ≤ total (fun i => a (i+1)) n :=
      Finset.sum_nonneg fun i _ => ha (i+1)
    have hmono : total b n ≤ total b (n+1) := by
      rw [total_last]
      exact le_add_of_nonneg_right (hb n)
    have hbound := (ih (fun i => a (i+1)) (fun i => ha (i+1))).trans
      (mul_le_mul_of_nonneg_left hmono hpos)
    rw [total_convolution_succ, total_head a n, add_mul]
    linarith only [hbound]

def beta (n : ℕ) : ℚ := 1 / (((n : ℚ)+1)*((n : ℚ)+2))

theorem beta_difference (n : ℕ) :
    beta n = ((n : ℚ)+1)⁻¹ - ((n : ℚ)+2)⁻¹ := by
  have h₁ : (n : ℚ)+1 ≠ 0 := by positivity
  have h₂ : (n : ℚ)+2 ≠ 0 := by positivity
  unfold beta
  field_simp [h₁, h₂]
  ring

private theorem total_beta (n : ℕ) : total beta n = 1-((n : ℚ)+1)⁻¹ := by
  induction n with
  | zero => norm_num [total]
  | succ n ih =>
    rw [total_last, ih, beta_difference]
    push_cast
    ring

def drop : ℕ → ℚ
  | 0 => 1/4
  | n+1 => (beta (n+1) +
      ∑ i : Fin (n+1), drop i.val * drop (n-i.val)) / 2
termination_by n => n
decreasing_by all_goals omega

theorem drop_zero : drop 0 = 1/4 := by rw [drop]

theorem drop_rec (n : ℕ) :
    2*drop (n+1) = beta (n+1) + convolution drop drop n := by
  conv_lhs => rw [drop]
  unfold convolution
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  have h := Fin.sum_univ_eq_sum_range (fun i => drop i * drop (n-i)) (n+1)
  rw [h]
  ring

theorem drop_nonneg (n : ℕ) : 0 ≤ drop n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [drop_zero]; norm_num
    | succ n =>
      have hbeta : 0 ≤ beta (n+1) := by unfold beta; positivity
      have hr : 0 ≤ convolution drop drop n := by
        unfold convolution
        apply Finset.sum_nonneg
        intro z hz
        have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
        exact mul_nonneg (ih z.1 (by omega)) (ih z.2 (by omega))
      linarith only [drop_rec n, hbeta, hr]

private theorem total_drop_step (n : ℕ) :
    2*total drop (n+1) = total beta (n+1) + total (convolution drop drop) n := by
  induction n with
  | zero => norm_num [total, drop_zero, beta]
  | succ n ih =>
    rw [total_last drop (n+1), total_last beta (n+1), total_last (convolution drop drop) n]
    linarith only [ih, drop_rec n]

theorem total_drop_le_one (n : ℕ) : total drop n ≤ 1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hpos : 0 ≤ total drop n := Finset.sum_nonneg fun i _ => drop_nonneg i
    have hsq : total drop n * total drop n ≤ 1 :=
      (mul_le_mul_of_nonneg_left ih hpos).trans (by simpa using ih)
    have ht := (triangle_bound drop drop drop_nonneg drop_nonneg n).trans hsq
    have hb : total beta (n+1) ≤ 1 := by
      rw [total_beta]
      have : 0 ≤ (((n+1 : ℕ) : ℚ)+1)⁻¹ := by positivity
      linarith
    linarith only [total_drop_step n, ht, hb]

def weight (n : ℕ) : ℚ := 1-total drop n

theorem weight_unit (n : ℕ) : 0 ≤ weight n ∧ weight n ≤ 1 := by
  have hp : 0 ≤ total drop n := Finset.sum_nonneg fun i _ => drop_nonneg i
  have hb := total_drop_le_one n
  unfold weight
  constructor <;> linarith

theorem weight_zero : weight 0 = 1 := by simp [weight, total]

theorem weight_step (n : ℕ) : weight (n+1) = weight n - drop n := by
  simp only [weight, total_last]
  ring

theorem weight_antitone : Antitone weight := by
  apply antitone_nat_of_succ_le
  intro n
  rw [weight_step]
  exact sub_le_self _ (drop_nonneg n)

end Erdos66Certificates.HarmonicWeights

#print axioms Erdos66Certificates.HarmonicWeights.triangle_bound
#print axioms Erdos66Certificates.HarmonicWeights.weight_unit
#print axioms Erdos66Certificates.HarmonicWeights.weight_antitone
