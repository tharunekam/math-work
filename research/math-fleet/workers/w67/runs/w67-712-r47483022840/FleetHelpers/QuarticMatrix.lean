import Mathlib

namespace FleetHelpers.QuarticMatrix

open Finset

/-- A pair of columns gives at most two parities across any three rows. -/
theorem three_signatures (a b c : Bool) : a=b ∨ a=c ∨ b=c := by
  cases a <;> cases b <;> cases c <;> decide

/-- The weighted fourth correlation of a two-colour matrix. -/
def correlation {ι κ : Type*} [Fintype κ] (q : κ → ℝ) (s : ι → κ → ℝ) (i j : ι) : ℝ :=
  ∑ y, q y * s i y * s j y

def energy {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℝ) (q : κ → ℝ)
    (s : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * (correlation q s i j)^2

theorem diagonal {ι κ : Type*} [Fintype κ] (q : κ → ℝ)
    (s : ι → κ → ℝ) (signs : ∀ i y, (s i y)^2=1) (mass : ∑ y, q y = 1) (i : ι) :
    correlation q s i i = 1 := by
  unfold correlation
  calc
    _ = ∑ y, q y := by
      apply sum_congr rfl
      intro y _
      rw [mul_assoc, ← pow_two, signs, mul_one]
    _ = 1 := mass

theorem collision_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (s : ι → κ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (signs : ∀ i y, (s i y)^2=1) (mass : ∑ y, q y = 1) :
    ∑ i, (p i)^2 ≤ energy p q s := by
  classical
  apply sum_le_sum
  intro i _
  calc
    (p i)^2 = p i * p i * (correlation q s i i)^2 := by rw [diagonal q s signs mass]; ring
    _ ≤ ∑ j, p i * p j * (correlation q s i j)^2 :=
      single_le_sum (fun j _ => mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)) (mem_univ i)

theorem collision_times_size {n : ℕ} (p : Fin n → ℝ) (mass : ∑ i, p i = 1) :
    1 ≤ (n : ℝ) * ∑ i, (p i)^2 := by
  have positive : 0 ≤ ∑ i, ((n : ℝ)*p i - 1)^2 :=
    sum_nonneg (fun i _ => sq_nonneg _)
  have expand : ∑ i, ((n : ℝ)*p i-1)^2 =
      (n : ℝ)^2 * (∑ i, (p i)^2) - 2*(n : ℝ)*(∑ i, p i) + n := by
    calc
      _ = ∑ i, ((n : ℝ)^2 * (p i)^2 - (2*(n : ℝ))*p i + 1) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [expand,mass] at positive
  cases n with
  | zero => simp at mass
  | succ k =>
    have pos : 0 < ((k+1 : ℕ) : ℝ) := by positivity
    by_contra! tooSmall
    have neg := mul_lt_mul_of_pos_left tooSmall pos
    nlinarith

theorem fourth_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (s : ι → κ → ℝ) :
    (∑ i, ∑ j, p i*p j*(∑ x, ∑ y, (q x*s i x*s j x)*(q y*s i y*s j y))) =
      energy p q s := by
  simp only [energy, correlation, pow_two, Finset.sum_mul, Finset.mul_sum]

theorem odd_indicator (v : ℝ) (sign : v^2=1) :
    2*(if v = -1 then (1 : ℝ) else 0)=1-v := by
  by_cases h : v = -1
  · simp [h]
  · have roots : (v-1)*(v+1)=0 := by nlinarith
    rcases mul_eq_zero.mp roots with h₁ | h₂
    · simp [show v=1 by linarith]
    · exact (h (by linarith)).elim

/-- Admission probability for mass a on rows, b on columns and fourth correlation U. -/
def density (a b U : ℝ) : ℝ := 4*a^3*b + 4*a*b^3 + 3*a^2*b^2*(1-U)

theorem exact_defect {a b U : ℝ} (mass : a+b=1) :
    11/16 - density a b U = (1/4-a*b)*(11/4-5*a*b)+3*(a*b)^2*U := by
  unfold density
  rw [show b=1-a by linarith]
  ring

theorem matrix_upper {a b U : ℝ} (ha : 0≤a) (hb : 0≤b) (hu : 0≤U) (mass : a+b=1) :
    density a b U ≤ 11/16 := by
  have z : a*b ≤ 1/4 := by nlinarith [sq_nonneg (a-b), congrArg (fun x : ℝ => x^2) mass]
  have pos : 0 ≤ (1/4-a*b)*(11/4-5*a*b) :=
    mul_nonneg (by linarith) (by linarith)
  have posU : 0 ≤ 3*(a*b)^2*U := by positivity
  linarith [exact_defect (U:=U) mass]

theorem finite_budget {a b U c : ℝ} (ha : 0≤a) (hb : 0≤b) (mass : a+b=1)
    (lower : c≤U) (hc : 0≤c) (hc_one : c≤1) :
    density a b U ≤ 11/16-3*c/16 := by
  have ab : a*b ≤ 1/4 := by nlinarith [sq_nonneg (a-b), congrArg (fun x : ℝ => x^2) mass]
  have abz : 0 ≤ a*b := mul_nonneg ha hb
  have extra : 0 ≤ (1/4-a*b)*((11-3*c)/4-(5+3*c)*a*b) := by
    apply mul_nonneg (by linarith)
    have lim := mul_le_mul_of_nonneg_left ab (show 0≤5+3*c by linarith)
    linarith
  have remain : 0 ≤ 3*(a*b)^2*(U-c) := mul_nonneg (by positivity) (by linarith)
  have gap := exact_defect (U:=U) mass
  nlinarith

theorem balanced_value (U : ℝ) : density (1/2) (1/2) U = 11/16-3*U/16 := by
  unfold density
  ring

end FleetHelpers.QuarticMatrix
