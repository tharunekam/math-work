import Mathlib

namespace Erdos552

theorem deficit_debit_log_three : (1:ℝ) ≤ Real.log 3 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (7:ℝ)/8 by norm_num)
  have hi : Real.log ((7:ℝ)/8) = -Real.log ((8:ℝ)/7) := by
    rw [show (7:ℝ)/8 = ((8:ℝ)/7)⁻¹ by norm_num, Real.log_inv]
  rw [hi] at h
  have hp : 0 < ((8:ℝ)/7)^8 := by positivity
  have hb : ((8:ℝ)/7)^8 ≤ 3 := by norm_num
  have hlog := (Real.log_le_log_iff hp (by norm_num : (0:ℝ)<3)).2 hb
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith only [h,hlog]

theorem deficit_debit_log (f c : ℝ)
    (hc : c ≤ 1/4) (hy : 0 < f/4+c) :
    Real.log (f/4+c) ≤ f/4+c-1-(1/2)*max 0 (1-f) := by
  by_cases hf : f ≤ 1
  · rw [max_eq_right (sub_nonneg.mpr hf)]
    have h := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<3) hy)
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hy.ne'] at h
    linarith only [hc,h,deficit_debit_log_three]
  · rw [max_eq_left (show 1-f ≤ 0 by linarith)]
    linarith only [Real.log_le_sub_one_of_pos hy]

theorem deficit_debit_ledger (m energy debit c err : ℝ)
    (h : 0 ≤ (m+energy-debit)/4+(c-1)*m-debit/2+err) :
    (3-4*c)*m+3*debit ≤ energy+4*err := by
  nlinarith only [h]

theorem deficit_debit_square (tau E i s b : ℝ)
    (ht : tau-E ≤ i+s+b) (hc : 3*(i+s) ≤ E) :
    tau-4*E/3 ≤ b := by linarith

theorem deficit_debit_half (tau E s debit b : ℝ)
    (ht : 1-tau+E ≤ debit+b) (hs : debit ≤ s)
    (hc : 2*s+3*debit ≤ E) :
    1-tau+4*E/5 ≤ b := by linarith

theorem deficit_debit_window (tau E e w : ℝ)
    (he : 0 ≤ e) (hw : 0 ≤ w)
    (hE : E ≤ 2591/12500+(9/20)*w^2)
    (h : (9/20)*(tau-943/1350)^2+(41209/390625)*e ≤ E-2591/12500) :
    943/1350-w ≤ tau ∧ tau ≤ 943/1350+w := by
  constructor
  · by_contra! ht
    have hpos := mul_pos (sub_pos.mpr ht)
      (show 0 < 943/1350-tau+w by linarith)
    nlinarith only [he,hE,h,hpos]
  · by_contra! ht
    have hpos := mul_pos (sub_pos.mpr ht)
      (show 0 < tau-943/1350+w by linarith)
    nlinarith only [he,hE,h,hpos]

theorem deficit_debit_half_tangent (tau E e b U : ℝ)
    (he : 0 ≤ e) (ht : tau ≤ U) (hU : U ≤ 1)
    (h : (9/20)*(tau-943/1350)^2+(41209/390625)*e ≤ E-2591/12500)
    (hb : 1-tau+4*E/5 ≤ b) :
    1-U+(4/5)*(2591/12500)+(9/25)*(U-943/1350)^2 ≤ b := by
  have hp := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 1-(9/25)*(U+tau-2*(943/1350)) by linarith)
  nlinarith only [he,h,hb,hp]

theorem deficit_debit_narrow (tau E e bs bh : ℝ)
    (he : 0 ≤ e) (hE : E ≤ 26/125)
    (h : (9/20)*(tau-943/1350)^2+(41209/390625)*e ≤ E-2591/12500)
    (hs : tau-4*E/3 ≤ bs) (hh : 1-tau+4*E/5 ≤ bh) :
    381/1000 ≤ bs ∧ 427/1000 ≤ bh := by
  have hw := deficit_debit_window tau E e (1/25) he (by norm_num)
    (by norm_num; linarith) h
  constructor
  · linarith [hw.1]
  · have ht := deficit_debit_half_tangent tau E e bh (997/1350) he
        (by linarith [hw.2]) (by norm_num) h hh
    linarith

theorem deficit_debit_wide (tau E e bs bh : ℝ)
    (he : 0 ≤ e) (hE : E ≤ 9/40) (ht : 1/2 ≤ tau)
    (h : (9/20)*(tau-943/1350)^2+(41209/390625)*e ≤ E-2591/12500)
    (hs : tau-4*E/3 ≤ bs) (hh : 1-tau+4*E/5 ≤ bh) :
    1/5 ≤ bs ∧ 283/1000 ≤ bh := by
  have hw := deficit_debit_window tau E e (897/1000-943/1350) he
    (by norm_num) (by norm_num; linarith) h
  constructor
  · linarith
  · have htop := deficit_debit_half_tangent tau E e bh (897/1000) he
        (by linarith [hw.2]) (by norm_num) h hh
    linarith

end Erdos552

#print axioms Erdos552.deficit_debit_log_three
#print axioms Erdos552.deficit_debit_log
#print axioms Erdos552.deficit_debit_ledger
#print axioms Erdos552.deficit_debit_square
#print axioms Erdos552.deficit_debit_half
#print axioms Erdos552.deficit_debit_window
#print axioms Erdos552.deficit_debit_half_tangent
#print axioms Erdos552.deficit_debit_narrow
#print axioms Erdos552.deficit_debit_wide
