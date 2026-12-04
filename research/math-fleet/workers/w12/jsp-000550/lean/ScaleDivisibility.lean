import IntervalDefect
import CenteredFive
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A center-scale divisibility and uniform height bound at length five. -/
namespace JSP550Scale
open JSP550Defect JSP550Search Finset

private theorem coefficients {n m : ℕ} (hnm : n < m) (h : lcmInterval m 5 = lcmInterval n 5) :
    ∃ a b : ℕ, 0 < a ∧ b ≤ 12 ∧ a * blockProduct m 5 = b * blockProduct n 5 := by
  rcases five_collision_equations hnm h with h|h|h|h|h|h|h
  · exact ⟨1,2,by decide,by decide,by simpa only [one_mul] using h⟩
  · exact ⟨1,3,by decide,by decide,by simpa only [one_mul] using h⟩
  · exact ⟨1,4,by decide,by decide,by simpa only [one_mul] using h⟩
  · exact ⟨1,6,by decide,by decide,by simpa only [one_mul] using h⟩
  · exact ⟨1,12,by decide,by decide,by simpa only [one_mul] using h⟩
  · exact ⟨2,3,by decide,by decide,h⟩
  · exact ⟨3,4,by decide,by decide,h⟩

private def outerFour (n : ℕ) : ℕ := (n+1)*(n+2)*(n+4)*(n+5)

private theorem product_split (n : ℕ) : blockProduct n 5 = (n+3)*outerFour n := by
  simp [blockProduct, outerFour]
  ring

private theorem four_lt {n m : ℕ} (hnm : n < m) : outerFour n < outerFour m := by
  unfold outerFour
  gcongr

private theorem cast_five (n : ℕ) : productFive (n:ℤ) = (blockProduct n 5 : ℤ) := by
  simp [productFive, blockProduct]
  ring

/-- A root z=d² divides the constant coefficient of the scale quadratic. -/
theorem scale_square_dvd {a b p q d : ℤ} (h : scalePolynomial a b p q (d^2) = 0) :
    d^2 ∣ 4*(b*q-a*p) := by
  refine ⟨(a*p^5-b*q^5)*d^2-5*(a*p^3-b*q^3), ?_⟩
  unfold scalePolynomial at h
  linear_combination -h

/-- Every common integer scale in every increasing five-term LCM collision
satisfies d²<48q. In particular this applies to d=gcd of the two centers. -/
theorem collision_scale_bound {n m d p q : ℕ} (hnm : n < m)
    (heq : lcmInterval m 5 = lcmInterval n 5)
    (hdq : d*q = n+3) (hdp : d*p = m+3) :
    d^2 < 48*q := by
  obtain ⟨a,b,ha,hb,hab⟩ := coefficients hnm heq
  have hd : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    simp [hz] at hdq
  have hp : 0 < p := by
    by_contra! h
    have hz : p = 0 := by omega
    simp [hz] at hdp
  have hf : 0 < outerFour n := by unfold outerFour; positivity
  have hcancel : (a*p)*outerFour m = (b*q)*outerFour n := by
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      d * (a*p*outerFour m) = a * ((d*p)*outerFour m) := by ring
      _ = b * ((d*q)*outerFour n) := by rw [hdp, hdq, ← product_split, ← product_split]; exact hab
      _ = d * (b*q*outerFour n) := by ring
  have hap : a*p < b*q := by
    have hh := Nat.mul_lt_mul_of_pos_left (four_lt hnm) (Nat.mul_pos ha hp)
    rw [hcancel] at hh
    exact (mul_lt_mul_iff_left₀ hf).mp hh
  have hx : (d:ℤ)*q-3 = n := by
    have h : (d:ℤ)*q = (n:ℤ)+3 := by exact_mod_cast hdq
    omega
  have hy : (d:ℤ)*p-3 = m := by
    have h : (d:ℤ)*p = (m:ℤ)+3 := by exact_mod_cast hdp
    omega
  have he : (a:ℤ)*productFive ((d:ℤ)*p-3) = b*productFive ((d:ℤ)*q-3) := by
    rw [hx, hy, cast_five, cast_five]
    exact_mod_cast hab
  have hz := (scaled_product_eq_iff _ _ _ _ _ (by exact_mod_cast hd.ne')).mp he
  have hapos : (0:ℤ) < a*p := by exact_mod_cast Nat.mul_pos ha hp
  have hbp : (a:ℤ)*p < b*q := by exact_mod_cast hap
  have hle := Int.le_of_dvd (show (0:ℤ) < 4*((b:ℤ)*q-a*p) by linarith) (scale_square_dvd hz)
  have hh : (b:ℤ)*q ≤ 12*q := by exact_mod_cast Nat.mul_le_mul_right q hb
  exact_mod_cast (show (d:ℤ)^2 < 48*(q:ℤ) by omega)

theorem collision_gcd_sq_lt {n m : ℕ} (hnm : n < m) (heq : lcmInterval m 5 = lcmInterval n 5) :
    ((n+3).gcd (m+3))^2 < 48*((n+3)/((n+3).gcd (m+3))) := by
  set d := (n+3).gcd (m+3)
  apply collision_scale_bound (p := (m+3)/d) hnm heq
  · rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  · rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

#print axioms scale_square_dvd
#print axioms collision_scale_bound
#print axioms collision_gcd_sq_lt

end JSP550Scale
