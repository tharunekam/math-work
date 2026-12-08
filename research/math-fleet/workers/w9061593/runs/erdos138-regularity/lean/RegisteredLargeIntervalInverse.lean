import FromInverse
import IntervalCubeSingleton

namespace E138Regularity
open Finset OMA.E138Regularity
open scoped BigOperators

/-- On a long host the original bias and original fitted progression are
required exactly as in the registered interval interface. -/
def LargeIntervalInverseAt (k d : ℕ) : Prop :=
  ∀ (M : ℕ), 0<M → 1<chapmanGain k d*(M:ℝ)^chapmanGain k d →
    ∀ χ : ℕ → Fin 2,
      (M:ℝ)^(d+2)*tolerance k^(2^(d+1)) ≤ integerCubeMass (d+1) M (balanced χ M) →
      ∃ b q m : ℕ, 0<q ∧ (∀ j<m, 1≤b+j*q ∧ b+j*q≤M) ∧
        chapmanGain k d*(M:ℝ)^chapmanGain k d≤(m:ℝ) ∧
        (density χ M+chapmanGain k d)*(m:ℝ)≤
          (((range m).filter fun j => χ (b+j*q)=0).card:ℝ)

/-- The actual degree-four Chapman–Prendiville gain is small enough for
the exact original singleton estimate at both k=6 and k=7. -/
theorem order_five_gain_fits_deficit (k : ℕ) :
    2*(4:ℝ)^5*chapmanGain k 4 ≤ tolerance k^32 := by
  let t := tolerance k
  have tpos : 0<t := by dsimp [t,tolerance]; positivity
  have tunit : t≤1 := by
    dsimp [t,tolerance]
    apply (div_le_one (by positivity)).mpr
    have lo : (1:ℝ) ≤ ((k+1:ℕ):ℝ)^3 := one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have lo2 : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have both := one_le_mul_of_one_le_of_one_le lo lo2
    nlinarith
  have half : intervalTolerance k=t/2 := by
    dsimp [t,intervalTolerance,tolerance]
    field_simp <;> ring
  let b := t/96
  have b0 : 0≤b := by dsimp [b];positivity
  have b1 : b≤1 := by dsimp [b];linarith
  let E : ℕ := 2^(4+1+2^(4+10))
  have nsmall : 32≤E := by
    change 2^5≤2^(5+2^14)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cp : b^E≤b^32 := by
    calc
      b^E = b^32*b^(E-32) := by rw [←pow_add];congr 1;omega
      _ ≤ b^32*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ b0 b1) (pow_nonneg b0 32)
      _ = _ := mul_one _
  have shape : chapmanGain k 4 = (1/4)*b^E := by
    unfold chapmanGain
    rw [half]
    change (1/4)*((t/2)/(8*(6:ℝ)))^E=(1/4)*b^E
    have same : (t/2)/(8*(6:ℝ))=b := by dsimp [b];ring
    rw [same]
  rw [shape]
  calc
    _ ≤ 2*(4:ℝ)^5*((1/4)*b^32) := by gcongr
    _ ≤ t^32 := by
      dsimp [b]
      rw [div_pow]
      have good : (2*(4:ℝ)^5*(1/4))/(96:ℝ)^32≤1 := by norm_num
      have h := mul_le_mul_of_nonneg_right good (pow_nonneg tpos.le 32)
      linarith only [show 2*(4:ℝ)^5*((1/4)*(t^32/(96:ℝ)^32)) =
          ((2*(4:ℝ)^5*(1/4))/(96:ℝ)^32)*t^32 by ring, h]

/-- For every k the remaining degree-four analytic obligation is precisely
the true large-host case; all shorter inputs now satisfy the original
registered input-output signature. -/
theorem order_five_interval_inverse_of_large (k : ℕ)
    (large : LargeIntervalInverseAt k 4) : IntervalInverseAt k 4 := by
  intro M hm χ energy
  by_cases big : 1<chapmanGain k 4*(M:ℝ)^chapmanGain k 4
  · exact large M hm big χ energy
  · have pos : 0<tolerance k^32 := by unfold tolerance; positivity
    exact red_singleton_of_short_length (s:=5) χ hm pos
      (order_five_gain_fits_deficit k) (le_of_not_gt big) energy

end E138Regularity
