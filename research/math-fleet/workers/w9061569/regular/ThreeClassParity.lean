import Mathlib

namespace Erdos552

theorem three_class_odd_high_pointwise (y : ℤ) (h : y ≤ -1) : y+2 ≤ y^2 := by
  have hp := mul_nonneg (show 0 ≤ -y-1 by omega) (show 0 ≤ 2-y by omega)
  nlinarith only [hp]

theorem three_class_all_pointwise (y : ℤ) : y ≤ y^2 := by
  by_cases hy : y ≤ 0
  · nlinarith only [hy, sq_nonneg y]
  · have hp := mul_nonneg (show 0 ≤ y by omega) (show 0 ≤ y-1 by omega)
    nlinarith only [hp]

theorem three_class_odd_high_sum {ι : Type*} (s : Finset ι) (y : ι → ℤ)
    (b : ι → Bool) (hy : ∀ i ∈ s, b i = true → y i ≤ -1) :
    (∑ i ∈ s, (y i + if b i then 2 else 0)) ≤ ∑ i ∈ s, (y i)^2 := by
  apply Finset.sum_le_sum
  intro i hi
  cases hb : b i
  · simpa [hb] using three_class_all_pointwise (y i)
  · simpa [hb] using three_class_odd_high_pointwise (y i) (hy i hi hb)

theorem three_class_odd_high_ledger (D m delta R Q : ℤ)
    (hQ : 0 ≤ Q)
    (hledger : R+Q = delta^2-(2*D+2)*delta-D^2+m*(D+1))
    (hR : (D+1)*delta-m+(D^2-m+delta) ≤ R) :
    2*D^2+(3*D+4)*delta-delta^2 ≤ m*(D+3) := by
  nlinarith only [hQ,hledger,hR]

theorem three_class_small_middle_surplus (D m delta : ℤ)
    (hD : 4 ≤ D) (hm : m ≤ 2*D) (hd : 0 ≤ delta)
    (hc : 2*(D+1)*delta*(D^2-m)+(2*D+1)*delta^2+m^2
      ≤ D^2*(m*(D+1)-D^2)) : delta ≤ D := by
  have hD0 : 0 ≤ D := by omega
  have hHalf : D^2 ≤ 2*(D^2-m) := by
    have hp := mul_nonneg hD0 (show 0 ≤ D-4 by omega)
    nlinarith only [hp, hm]
  have h1 := mul_le_mul_of_nonneg_left hHalf
    (mul_nonneg (show 0 ≤ D+1 by omega) hd)
  have h2 := mul_nonneg (show 0 ≤ 2*D+1 by omega) (sq_nonneg delta)
  have h3 := mul_nonneg (mul_nonneg (sq_nonneg D) (show 0 ≤ D+1 by omega))
    (show 0 ≤ 2*D-m by omega)
  have h4 : D^2*((D+1)*delta) ≤ D^2*(D^2+2*D) := by
    nlinarith only [h1,h2,h3,hc,sq_nonneg m]
  by_contra! hh
  have hh2 := mul_nonneg (mul_nonneg (sq_nonneg D) (show 0 ≤ D+1 by omega))
    (show 0 ≤ delta-(D+1) by omega)
  have hh3 : 0 < D^2 := by positivity
  nlinarith only [h4,hh2,hh3]

theorem three_class_parity_small_bound (D m delta : ℤ)
    (hd : 0 ≤ delta) (hdD : delta ≤ D)
    (hp : 2*D^2+(3*D+4)*delta-delta^2 ≤ m*(D+3)) :
    2*D^2+(2*D+4)*delta ≤ m*(D+3) := by
  have hh := mul_nonneg hd (show 0 ≤ D-delta by omega)
  nlinarith only [hh,hp]

end Erdos552

#print axioms Erdos552.three_class_odd_high_pointwise
#print axioms Erdos552.three_class_all_pointwise
#print axioms Erdos552.three_class_odd_high_sum
#print axioms Erdos552.three_class_odd_high_ledger
#print axioms Erdos552.three_class_small_middle_surplus
#print axioms Erdos552.three_class_parity_small_bound
