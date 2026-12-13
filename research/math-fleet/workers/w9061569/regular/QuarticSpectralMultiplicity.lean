import Mathlib

namespace Erdos552

theorem quartic_affine_slope_lattice (k μ : ℤ) (x y : ℝ)
    (hx : 149/100 ≤ x) (hx' : x ≤ 151/100)
    (hy : 0 ≤ y) (hy' : y ≤ 2251/1000)
    (h : y = (μ : ℝ)+(k : ℝ)*x)
    (hp : 0 ≤ k → 0 ≤ μ+k)
    (hn : k ≤ 0 → 0 ≤ μ+2*k) :
    -4 ≤ k ∧ k ≤ 4 ∧ 2*μ+3*k ≤ 4 ∧ -9 ≤ μ ∧ μ ≤ 9 := by
  have hklo : -4 ≤ k := by
    by_contra! hbad
    have hki : k ≤ -5 := by omega
    have hkr : (k : ℝ) ≤ -5 := by exact_mod_cast hki
    have hmi := hn (by omega)
    have hmr : 0 ≤ (μ : ℝ)+2*(k : ℝ) := by exact_mod_cast hmi
    have hh := mul_nonneg (show 0 ≤ -(k : ℝ) by linarith) (show 0 ≤ 151/100-x by linarith)
    nlinarith
  have hkhi : k ≤ 4 := by
    by_contra! hbad
    have hki : 5 ≤ k := by omega
    have hkr : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hki
    have hmi := hp (by omega)
    have hmr : 0 ≤ (μ : ℝ)+(k : ℝ) := by exact_mod_cast hmi
    have hh := mul_nonneg (show 0 ≤ (k : ℝ) by linarith) (show 0 ≤ x-149/100 by linarith)
    nlinarith
  have hkl : (-4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hklo
  have hkh : (k : ℝ) ≤ 4 := by exact_mod_cast hkhi
  have hshift : (k : ℝ)*(3/2-x) ≤ 4/100 := by
    by_cases hs : 0 ≤ (k : ℝ)
    · have hh := mul_nonneg hs (show 0 ≤ x-149/100 by linarith)
      nlinarith
    · have hh := mul_nonneg (show 0 ≤ -(k : ℝ) by linarith) (show 0 ≤ 151/100-x by linarith)
      nlinarith
  have hlat : 2*(μ : ℝ)+3*(k : ℝ) < 5 := by nlinarith
  have hlat' : 2*μ+3*k < 5 := by exact_mod_cast hlat
  have hl := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ (k : ℝ)+4 by linarith)
  have hu := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ 4-(k : ℝ) by linarith)
  have hml : (-9 : ℝ) ≤ (μ : ℝ) := by nlinarith
  have hmh : (μ : ℝ) ≤ 9 := by nlinarith
  exact ⟨hklo,hkhi,by omega,by exact_mod_cast hml,by exact_mod_cast hmh⟩

theorem quartic_general_leave_row (d s l n k μ B t q H : ℝ)
    (hl : l = d+s)
    (hH : H = d*t+(d-q)*B)
    (hr : l*l = B*l+μ*(n-d-1)+d*t+l+k*(d*l-d+q)) :
    (s+q)*B = l*l-l-μ*(n-d-1)-H-k*(d*l-d+q) := by
  rw [hl] at hr ⊢
  linarith [hH,hr]

theorem quartic_affine_error_budget (d s q μ k : ℝ)
    (hd : 0 ≤ d) (hs0 : 0 ≤ s) (hs : d/2-3/2 ≤ s) (hs' : s ≤ d/2)
    (hq : 0 ≤ q) (hq' : q ≤ d)
    (hm : -9 ≤ μ) (hk : -4 ≤ k) (hco : 2*μ+3*k ≤ 4) :
    μ*(d*d+s-d)+k*(d*(d+s)-d+q) ≤ 2*d*d+19*d := by
  have h1 : μ*(s-d) ≤ 9*d := by
    have hh := mul_nonneg (show 0 ≤ μ+9 by linarith) (show 0 ≤ d-s by linarith)
    nlinarith
  let E : ℝ := d*(s-d/2)-d+q
  have hE0 : E ≤ 0 := by
    dsimp [E]
    nlinarith [mul_nonneg hd (show 0 ≤ d/2-s by linarith)]
  have hE1 : -5*d/2 ≤ E := by
    dsimp [E]
    nlinarith [mul_nonneg hd (show 0 ≤ s-d/2+3/2 by linarith)]
  have h2 : k*E ≤ 10*d := by
    have hh := mul_nonneg (show 0 ≤ k+4 by linarith) (show 0 ≤ -E by linarith)
    nlinarith
  have h3 := mul_nonneg (show 0 ≤ 2-μ-3*k/2 by linarith) (sq_nonneg d)
  dsimp [E] at h2
  nlinarith

theorem quartic_affine_coefficient_lower (d s q l B H Z : ℝ)
    (hd : 100000000 ≤ d)
    (hs : 4999*d/10000 ≤ s) (hs' : s ≤ d/2)
    (hq : 0 ≤ q) (hq' : q ≤ d)
    (hl : l = d+s) (hH : H ≤ d*d/5000)
    (hZ : Z ≤ 2*d*d+19*d)
    (hr : (s+q)*B = l*l-l-H-Z) :
    165*d/1000 ≤ B := by
  have hd0 : 0 ≤ d := by linarith
  have hs0 : 0 < s+q := by linarith
  have hl0 : 14999*d/10000 ≤ l := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hl0) (show 0 ≤ l+14999*d/10000 by linarith)
  have hdd := mul_nonneg hd0 (show 0 ≤ d/10000-41/2 by linarith)
  by_contra! hb
  have h1 := mul_lt_mul_of_pos_left hb hs0
  have h2 := mul_nonneg (show 0 ≤ 165*d/1000 by linarith) (show 0 ≤ 3*d/2-(s+q) by linarith)
  nlinarith

theorem quartic_bulk_row_elimination (d l n k μ B r δ : ℝ)
    (hb : r*r+r*B = l-μ-k*δ)
    (hr : l*l = B*l+μ*(n-d-1)+d*(μ+k*r)+l+k*(d*l-δ)) :
    k*δ*(l+r) = r*μ*(n-1)+r*k*d*(l+r)-(μ+r*(r-1))*l-(r-1)*l*l := by
  linear_combination l*hb+r*hr

theorem quartic_bulk_band_residual (d x k μ r δ : ℝ)
    (hlead : 4*r*μ+6*r*k = 9*(r-1))
    (h : k*δ*(3*d/2-x+r) =
      r*μ*(d*d+d/2-x)+r*k*d*(3*d/2-x+r)-
      (μ+r*(r-1))*(3*d/2-x)-(r-1)*(3*d/2-x)^2) :
    k*δ*(3*d/2+r-x) =
      d*((r-3)*μ/2+r*k*(r-x)-3*r*(r-1)/2+3*(r-1)*x)
      +(r-1)*x*(r-μ-x) := by
  linear_combination h+(d*d/4)*hlead

theorem quartic_outlier_multiplicity_ledger (k u v M Y C0 C1 : ℝ)
    (h0 : (u-v)*M+k*Y = C0)
    (h1 : (k*k-(u-v))*Y-k*v*M = C1) :
    ((u-v)^2-k*k*u)*M = k*C1-(k*k-(u-v))*C0 := by
  linear_combination k*h1-(k*k-(u-v))*h0

theorem quartic_integer_remainder (den rem M base : ℤ)
    (hd : 0 < den) (hr0 : rem ≠ 0) (hr1 : -den < rem) (hr2 : rem < den)
    (h : den*(M-base) = rem) : False := by
  have hn : M-base ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    exact hr0 h.symm
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hm : M-base ≤ -1 := by omega
    have hh := mul_le_mul_of_nonneg_left hm (le_of_lt hd)
    nlinarith
  · have hm : 1 ≤ M-base := by omega
    have hh := mul_le_mul_of_nonneg_left hm (le_of_lt hd)
    nlinarith

theorem quartic_multiplicity_row_1 (d M Y : ℝ)
    (h0 : ((d+2)-(d/2-1))*M+(1 : ℝ)*Y = (d*d+2*(d*d+d/2+1)-(d+2)))
    (h1 : ((1 : ℝ)*(1 : ℝ)-((d+2)-(d/2-1)))*Y-(1 : ℝ)*(d/2-1)*M = ((d*d+d/2+1)*(d)-d^3+(d+2)*d)) :
    (d*d+8*d+28)*(M-(6*d-18)) = -12*(d-42) := by
  have h := quartic_outlier_multiplicity_ledger (1 : ℝ) (d+2) (d/2-1) M Y (d*d+2*(d*d+d/2+1)-(d+2)) ((d*d+d/2+1)*(d)-d^3+(d+2)*d) h0 h1
  linear_combination 4*h

theorem quartic_multiplicity_gap_1 (d M : ℤ) (hd : 10000 ≤ d)
    (h : (d*d+8*d+28)*(M-(6*d-18)) = -12*(d-42)) : False := by
  have hsq := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d-10000 by omega)
  refine quartic_integer_remainder (d*d+8*d+28) (-12*(d-42)) M (6*d-18) ?_ ?_ ?_ ?_ h
  all_goals nlinarith [hsq]

theorem quartic_multiplicity_row_2 (d M Y : ℝ)
    (h0 : ((d+2)-(d/2-1/2))*M+(1 : ℝ)*Y = (d*d+2*(d*d+d/2+1/2)-(d+2)))
    (h1 : ((1 : ℝ)*(1 : ℝ)-((d+2)-(d/2-1/2)))*Y-(1 : ℝ)*(d/2-1/2)*M = ((d*d+d/2+1/2)*(d-1)-d^3+(d+2)*d)) :
    (d*d+6*d+17)*(M-(6*d-16)) = 264 := by
  have h := quartic_outlier_multiplicity_ledger (1 : ℝ) (d+2) (d/2-1/2) M Y (d*d+2*(d*d+d/2+1/2)-(d+2)) ((d*d+d/2+1/2)*(d-1)-d^3+(d+2)*d) h0 h1
  linear_combination 4*h

theorem quartic_multiplicity_gap_2 (d M : ℤ) (hd : 10000 ≤ d)
    (h : (d*d+6*d+17)*(M-(6*d-16)) = 264) : False := by
  have hsq := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d-10000 by omega)
  refine quartic_integer_remainder (d*d+6*d+17) (264) M (6*d-16) ?_ ?_ ?_ ?_ h
  all_goals nlinarith [hsq]

theorem quartic_multiplicity_row_3 (d M Y : ℝ)
    (h0 : ((d+2)-(d/2))*M+(1 : ℝ)*Y = (d*d+2*(d*d+d/2)-(d+2)))
    (h1 : ((1 : ℝ)*(1 : ℝ)-((d+2)-(d/2)))*Y-(1 : ℝ)*(d/2)*M = ((d*d+d/2)*(d-2)-d^3+(d+2)*d)) :
    (d*d+4*d+8)*(M-(6*d-14)) = 8*(d+13) := by
  have h := quartic_outlier_multiplicity_ledger (1 : ℝ) (d+2) (d/2) M Y (d*d+2*(d*d+d/2)-(d+2)) ((d*d+d/2)*(d-2)-d^3+(d+2)*d) h0 h1
  linear_combination 4*h

theorem quartic_multiplicity_gap_3 (d M : ℤ) (hd : 10000 ≤ d)
    (h : (d*d+4*d+8)*(M-(6*d-14)) = 8*(d+13)) : False := by
  have hsq := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d-10000 by omega)
  refine quartic_integer_remainder (d*d+4*d+8) (8*(d+13)) M (6*d-14) ?_ ?_ ?_ ?_ h
  all_goals nlinarith [hsq]

theorem quartic_multiplicity_row_4 (d M Y : ℝ)
    (h0 : ((d+2)-(d/2+1/2))*M+(1 : ℝ)*Y = (d*d+2*(d*d+d/2-1/2)-(d+2)))
    (h1 : ((1 : ℝ)*(1 : ℝ)-((d+2)-(d/2+1/2)))*Y-(1 : ℝ)*(d/2+1/2)*M = ((d*d+d/2-1/2)*(d-3)-d^3+(d+2)*d)) :
    ((d+1)^2)*(M-(6*d-12)) = 12*(d+1) := by
  have h := quartic_outlier_multiplicity_ledger (1 : ℝ) (d+2) (d/2+1/2) M Y (d*d+2*(d*d+d/2-1/2)-(d+2)) ((d*d+d/2-1/2)*(d-3)-d^3+(d+2)*d) h0 h1
  linear_combination 4*h

theorem quartic_multiplicity_gap_4 (d M : ℤ) (hd : 10000 ≤ d)
    (h : ((d+1)^2)*(M-(6*d-12)) = 12*(d+1)) : False := by
  have hsq := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d-10000 by omega)
  refine quartic_integer_remainder ((d+1)^2) (12*(d+1)) M (6*d-12) ?_ ?_ ?_ ?_ h
  all_goals nlinarith [hsq]

theorem quartic_multiplicity_row_5 (d M Y : ℝ)
    (h0 : ((d+2)-(d/2+3/2))*M+(3 : ℝ)*Y = (d*d+2*(d*d+d/2-1/2)-(d+2)))
    (h1 : ((3 : ℝ)*(3 : ℝ)-((d+2)-(d/2+3/2)))*Y-(3 : ℝ)*(d/2+3/2)*M = ((d*d+d/2-1/2)*(d-3)-d^3+(d+2)*d)) :
    (d*d-34*d-71)*(M-(6*d+84)) = 468*(7*d+13) := by
  have h := quartic_outlier_multiplicity_ledger (3 : ℝ) (d+2) (d/2+3/2) M Y (d*d+2*(d*d+d/2-1/2)-(d+2)) ((d*d+d/2-1/2)*(d-3)-d^3+(d+2)*d) h0 h1
  linear_combination 4*h

theorem quartic_multiplicity_gap_5 (d M : ℤ) (hd : 10000 ≤ d)
    (h : (d*d-34*d-71)*(M-(6*d+84)) = 468*(7*d+13)) : False := by
  have hsq := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d-10000 by omega)
  refine quartic_integer_remainder (d*d-34*d-71) (468*(7*d+13)) M (6*d+84) ?_ ?_ ?_ ?_ h
  all_goals nlinarith [hsq]

theorem quartic_multiplicity_row_6 (d M Y : ℝ)
    (h0 : ((d+2)-(d/2-1/2))*M+(-1 : ℝ)*Y = (d*d+2*(d*d+d/2-1/2)-(d+2)))
    (h1 : ((-1 : ℝ)*(-1 : ℝ)-((d+2)-(d/2-1/2)))*Y-(-1 : ℝ)*(d/2-1/2)*M = ((d*d+d/2-1/2)*(d-3)-d^3+(d+2)*d)) :
    (d*d+6*d+17)*(M-(6*d-12)) = -36*(d-5) := by
  have h := quartic_outlier_multiplicity_ledger (-1 : ℝ) (d+2) (d/2-1/2) M Y (d*d+2*(d*d+d/2-1/2)-(d+2)) ((d*d+d/2-1/2)*(d-3)-d^3+(d+2)*d) h0 h1
  linear_combination 4*h

theorem quartic_multiplicity_gap_6 (d M : ℤ) (hd : 10000 ≤ d)
    (h : (d*d+6*d+17)*(M-(6*d-12)) = -36*(d-5)) : False := by
  have hsq := mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ d-10000 by omega)
  refine quartic_integer_remainder (d*d+6*d+17) (-36*(d-5)) M (6*d-12) ?_ ?_ ?_ ?_ h
  all_goals nlinarith [hsq]

#print axioms Erdos552.quartic_affine_slope_lattice
#print axioms Erdos552.quartic_general_leave_row
#print axioms Erdos552.quartic_affine_error_budget
#print axioms Erdos552.quartic_affine_coefficient_lower
#print axioms Erdos552.quartic_bulk_row_elimination
#print axioms Erdos552.quartic_bulk_band_residual
#print axioms Erdos552.quartic_outlier_multiplicity_ledger
#print axioms Erdos552.quartic_integer_remainder
#print axioms Erdos552.quartic_multiplicity_row_1
#print axioms Erdos552.quartic_multiplicity_gap_1
#print axioms Erdos552.quartic_multiplicity_row_2
#print axioms Erdos552.quartic_multiplicity_gap_2
#print axioms Erdos552.quartic_multiplicity_row_3
#print axioms Erdos552.quartic_multiplicity_gap_3
#print axioms Erdos552.quartic_multiplicity_row_4
#print axioms Erdos552.quartic_multiplicity_gap_4
#print axioms Erdos552.quartic_multiplicity_row_5
#print axioms Erdos552.quartic_multiplicity_gap_5
#print axioms Erdos552.quartic_multiplicity_row_6
#print axioms Erdos552.quartic_multiplicity_gap_6

end Erdos552
