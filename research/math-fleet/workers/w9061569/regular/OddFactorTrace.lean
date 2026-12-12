import Mathlib

namespace Erdos552

theorem odd_factor_truncation (a m e : ℝ) (ha : 0 ≤ a) (hm : 1 ≤ m)
    (he : 0 ≤ e) (hc : e ≤ 1/2) (hd : e ≤ |a-m|) :
    (2*m-1/2)*e ≤ |a^2-m^2| := by
  by_cases h : m ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
    have hs : 0 ≤ a^2-m^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+m by linarith)]
    rw [abs_of_nonneg hs]
    nlinarith [mul_nonneg (show 0 ≤ a-m-e by linarith) (show 0 ≤ a+m by linarith),
      mul_nonneg he (show 0 ≤ a-m+1/2 by linarith)]
  · have h' : a ≤ m := le_of_lt (lt_of_not_ge h)
    rw [abs_of_nonpos (sub_nonpos.mpr h')] at hd
    have hs : a^2-m^2 ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ m+a by linarith)]
    rw [abs_of_nonpos hs]
    nlinarith [mul_nonneg (show 0 ≤ m-e-a by linarith) (show 0 ≤ m-e+a by linarith),
      mul_nonneg he (show 0 ≤ 1/2-e by linarith)]

theorem odd_factor_three_truncate (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (h : 1/2 ≤ x+y+z) :
    1/2 ≤ min x (1/2)+min y (1/2)+min z (1/2) := by
  have hxn : 0 ≤ min x (1/2) := le_min hx (by norm_num)
  have hyn : 0 ≤ min y (1/2) := le_min hy (by norm_num)
  have hzn : 0 ≤ min z (1/2) := le_min hz (by norm_num)
  by_cases h1 : x ≤ 1/2
  · by_cases h2 : y ≤ 1/2
    · by_cases h3 : z ≤ 1/2
      · rw [min_eq_left h1, min_eq_left h2, min_eq_left h3]
        exact h
      · rw [min_eq_right (le_of_not_ge h3)]
        linarith
    · rw [min_eq_right (le_of_not_ge h2)]
      linarith
  · rw [min_eq_right (le_of_not_ge h1)]
    linarith

theorem odd_factor_half_integer (a k : ℤ) :
    (1/2 : ℝ) ≤ |(a:ℝ)-(k:ℝ)+3/2| := by
  have h : a-k ≤ -2 ∨ -1 ≤ a-k := by omega
  rcases h with h | h
  · have hh : (a:ℝ)-(k:ℝ) ≤ -2 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : -1 ≤ (a:ℝ)-(k:ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem odd_factor_signed_center (x : ℝ) (m : ℤ) :
    ∃ k : ℤ, |x+1/2-(k:ℝ)| = abs (abs (x+1/2)-(m:ℝ)) := by
  by_cases h : 0 ≤ x+1/2
  · exact ⟨m, by rw [abs_of_nonneg h]⟩
  · refine ⟨-m, ?_⟩
    rw [abs_of_nonpos (le_of_not_ge h), Int.cast_neg]
    calc
      |x+1/2-(-(m:ℝ))| = |- (-(x+1/2)-(m:ℝ))| := by congr 1 <;> ring
      _ = |-(x+1/2)-(m:ℝ)| := abs_neg _

theorem odd_factor_cubic_trace_deviation (x y z : ℝ) (a m : ℤ)
    (h : x+y+z=(a:ℝ)) :
    1/2 ≤ abs (abs (x+1/2)-(m:ℝ))+abs (abs (y+1/2)-(m:ℝ))+abs (abs (z+1/2)-(m:ℝ)) := by
  obtain ⟨k1,h1⟩ := odd_factor_signed_center x m
  obtain ⟨k2,h2⟩ := odd_factor_signed_center y m
  obtain ⟨k3,h3⟩ := odd_factor_signed_center z m
  rw [← h1, ← h2, ← h3]
  have hh := odd_factor_half_integer a (k1+k2+k3)
  have he : (a:ℝ)-((k1+k2+k3:ℤ):ℝ)+3/2 =
      (x+1/2-(k1:ℝ))+(y+1/2-(k2:ℝ))+(z+1/2-(k3:ℝ)) := by
    push_cast
    linarith
  rw [he] at hh
  have h12 := abs_add_le (x+1/2-(k1:ℝ)) (y+1/2-(k2:ℝ))
  have h123 := abs_add_le ((x+1/2-(k1:ℝ))+(y+1/2-(k2:ℝ))) (z+1/2-(k3:ℝ))
  linarith

theorem odd_factor_scalar_residual (x m : ℝ) (hm : 1 ≤ m) :
    (2*m-1/2)*min (abs (abs (x+1/2)-m)) (1/2) ≤ |x^2+x-m^2|+1/4 := by
  have h := odd_factor_truncation (abs (x+1/2)) m (min (abs (abs (x+1/2)-m)) (1/2))
    (abs_nonneg _) hm (le_min (abs_nonneg _) (by norm_num))
    (min_le_right _ _) (min_le_left _ _)
  rw [sq_abs] at h
  have he : (x+1/2)^2-m^2 = (x^2+x-m^2)+1/4 := by ring
  rw [he] at h
  have hh := abs_add_le (x^2+x-m^2) (1/4:ℝ)
  norm_num at hh
  linarith

theorem odd_factor_cubic_residual_l1 (x y z : ℝ) (a m : ℤ)
    (hm : 1 ≤ (m:ℝ)) (h : x+y+z=(a:ℝ)) :
    (m:ℝ)-1 ≤ |x^2+x-(m:ℝ)^2|+|y^2+y-(m:ℝ)^2|+|z^2+z-(m:ℝ)^2| := by
  have ht := odd_factor_three_truncate (abs (abs (x+1/2)-(m:ℝ)))
    (abs (abs (y+1/2)-(m:ℝ))) (abs (abs (z+1/2)-(m:ℝ)))
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (odd_factor_cubic_trace_deviation x y z a m h)
  have hp := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(m:ℝ)-1/2 by linarith)
  have h1 := odd_factor_scalar_residual x m hm
  have h2 := odd_factor_scalar_residual y m hm
  have h3 := odd_factor_scalar_residual z m hm
  linarith only [hp,h1,h2,h3]

theorem odd_factor_cubic_residual (x y z : ℝ) (a m : ℤ)
    (hm : 1 ≤ (m:ℝ)) (h : x+y+z=(a:ℝ)) :
    ((m:ℝ)-1)^2 ≤ 3*((x^2+x-(m:ℝ)^2)^2+(y^2+y-(m:ℝ)^2)^2+
      (z^2+z-(m:ℝ)^2)^2) := by
  let u := x^2+x-(m:ℝ)^2
  let v := y^2+y-(m:ℝ)^2
  let w := z^2+z-(m:ℝ)^2
  change ((m:ℝ)-1)^2 ≤ 3*(u^2+v^2+w^2)
  have hh : (m:ℝ)-1 ≤ |u|+|v|+|w| := odd_factor_cubic_residual_l1 x y z a m hm h
  have hsq : ((m:ℝ)-1)^2 ≤ (|u|+|v|+|w|)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ |u|+|v|+|w|+((m:ℝ)-1) by linarith [abs_nonneg u,abs_nonneg v,abs_nonneg w])]
  nlinarith [sq_nonneg (|u|-|v|),sq_nonneg (|v|-|w|),sq_nonneg (|u|-|w|),
    sq_abs u,sq_abs v,sq_abs w]

end Erdos552

#print axioms Erdos552.odd_factor_truncation
#print axioms Erdos552.odd_factor_three_truncate
#print axioms Erdos552.odd_factor_half_integer
#print axioms Erdos552.odd_factor_signed_center
#print axioms Erdos552.odd_factor_cubic_trace_deviation
#print axioms Erdos552.odd_factor_scalar_residual
#print axioms Erdos552.odd_factor_cubic_residual_l1
#print axioms Erdos552.odd_factor_cubic_residual
