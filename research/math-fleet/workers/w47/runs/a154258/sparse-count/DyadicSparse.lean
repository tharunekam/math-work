module

public import SharpLog
import all SharpLog
import all ExactClass
import all NumericHeight
public import Mathlib.Tactic.GCongr

public section

open scoped goldenRatio

namespace A154258.PeriodCount

/-- A quadratic counting law in log X with an O(log X) error gives a linear
bound in log X for the incremental count on every doubling interval. -/
theorem dyadic_of_log_main_term {f : ℕ → ℝ} {A E : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : ∀ X ≥ N, |f X - A * (Real.log X)^2| ≤ E * (1 + Real.log X))
    {X : ℕ} (hN : N ≤ X) (hX : 1 ≤ X) :
    f (2*X) - f X ≤ (2*A+3*E) * (1+Real.log X) := by
  let L := Real.log (X : ℝ)
  let z := Real.log (2 : ℝ)
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hpos : (0 : ℝ) < X := by linarith
  have hL : 0 ≤ L := Real.log_nonneg h1
  have hz : 0 ≤ z := Real.log_nonneg (by norm_num)
  have hz' : z ≤ 1 := by
    calc
      z ≤ (2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 1 := by norm_num
  have hzsq : z^2 ≤ 1 := pow_le_one₀ hz hz'
  have hlog : Real.log ((2*X : ℕ) : ℝ) = z+L := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hpos.ne']
  have hhi := (abs_le.mp (h (2*X) (by omega))).2
  rw [hlog] at hhi
  have hlo := (abs_le.mp (h X hN)).1
  change -(E*(1+L)) ≤ f X-A*L^2 at hlo
  change f (2*X)-f X ≤ (2*A+3*E)*(1+L)
  calc
    _ ≤ A*((z+L)^2-L^2) + E*(2+2*L+z) := by nlinarith only [hhi,hlo]
    _ ≤ A*(1+2*L) + E*(3+2*L) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ hA
        nlinarith only [hzsq,mul_nonneg (sub_nonneg.mpr hz') hL]
      · exact mul_le_mul_of_nonneg_left (by linarith only [hz']) hE
    _ ≤ (2*A+3*E)*(1+L) := by nlinarith only [hA,mul_nonneg hE hL]

/-- In an unsupported residue class every sufficiently large interval (X,2X]
contains at most C(1+log X) distinct represented integers. -/
theorem unsupported_dyadic_count {M r d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hperiod : ∀ i k : ℕ, Nat.fib (i+d*k) ≡ Nat.fib i [MOD 2*M])
    (hu : A154258.Criterion.Unsupported M r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ≥ max 1 (height d (M+5)),
      ((representedThrough M r (2*X)).card : ℝ) - (representedThrough M r X).card
        ≤ C*(1+Real.log X) := by
  let A : ℝ := ((residueTable M r d).card : ℝ) /
    (2*(d:ℝ)^2*(Real.log φ)^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨E,hE,h⟩ := unsupported_log_main_term hM hd hperiod hu
  refine ⟨2*A+3*E,by positivity,?_⟩
  intro X hX
  apply dyadic_of_log_main_term (f := fun n => ((representedThrough M r n).card : ℝ))
    (N := height d (M+5)) hA hE
  · intro n hn
    simpa [A, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h n hn
  · exact (le_max_right ..).trans hX
  · exact (le_max_left ..).trans hX

end A154258.PeriodCount

#print axioms A154258.PeriodCount.dyadic_of_log_main_term
#print axioms A154258.PeriodCount.unsupported_dyadic_count
