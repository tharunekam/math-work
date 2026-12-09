import SkeletonChain.SkeletonRelease

/-! Unit boundary walks surrounding another point of a triangle-free plane packing. -/

open E99.Release InnerProductGeometry
open scoped Real BigOperators

namespace W57.OccupiedFace

/-- Each unit edge subtends strictly less than 60° at a separate point unless
the three sites are an equilateral unit triangle. -/
theorem step_angle_lt {u v q : ℂ} (huv : dist u v = 1)
    (hu : 1 ≤ dist u q) (hv : 1 ≤ dist v q)
    (hno : dist u q = 1 → dist v q ≠ 1) :
    |Complex.arg ((v-q)/(u-q))| < Real.pi/3 := by
  simp only [dist_eq_norm] at hu hv hno
  have hu0 : 0 < ‖u-q‖ := zero_lt_one.trans_le hu
  have hv0 : 0 < ‖v-q‖ := zero_lt_one.trans_le hv
  have hprod : 1 < ‖v-q‖*‖u-q‖ := by
    rcases hu.eq_or_lt with he | ht
    · have hvs : 1 < ‖v-q‖ := lt_of_le_of_ne hv (Ne.symm (hno he.symm))
      simpa only [← he,mul_one] using hvs
    · calc
        1 < ‖u-q‖ := ht
        _ = 1*‖u-q‖ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hv hu0.le
  have law := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle (v-q) (u-q)
  have hs : ‖v-q-(u-q)‖ = 1 := by
    rw [show v-q-(u-q)=v-u by abel,← dist_eq_norm,dist_comm]
    exact huv
  rw [hs,one_mul] at law
  have hcos : 1/2 < Real.cos (angle (v-q) (u-q)) := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left h
      (show 0 ≤ 2*‖v-q‖*‖u-q‖ by positivity)
    nlinarith only [law,hm,hprod,sq_nonneg (‖v-q‖-‖u-q‖)]
  rw [← Complex.angle_eq_abs_arg (norm_pos_iff.mp hv0) (norm_pos_iff.mp hu0)]
  by_contra! hb
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ Real.pi/3) (angle_le_pi (v-q) (u-q)) hb
  rw [Real.cos_pi_div_three] at hh
  linarith

private theorem wind_le (q : ℂ) : ∀ (u : ℂ) (L : List ℂ),
    (u :: L).IsChain (fun x y => |Complex.arg ((y-q)/(x-q))| < Real.pi/3) →
      |windSum q (u :: L)| ≤ (L.length : ℝ)*(Real.pi/3)
  | u, [], _ => by simp [windSum]
  | u, v :: L, h => by
    obtain ⟨hh,ht⟩ := List.isChain_cons_cons.mp h
    have ih := wind_le q v L ht
    have hsub := abs_add_le (Complex.arg ((v-q)/(u-q))) (windSum q (v::L))
    simp only [windSum,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,hsub,hh]

/-- A unit boundary walk with nonzero full winding about another triangle-free
separated site contains at least seven edge occurrences, including repetitions. -/
theorem seven_le_of_winding (u q : ℂ) (L : List ℂ)
    (hp : (u :: L).IsChain (fun x y => dist x y = 1))
    (hsep : ∀ x ∈ u :: L, 1 ≤ dist x q)
    (hno : ∀ x ∈ u :: L, ∀ y ∈ u :: L, dist x y = 1 → dist x q = 1 → dist y q ≠ 1)
    (hw : 2*Real.pi ≤ |windSum q (u :: L)|) : 7 ≤ L.length := by
  have hc := (isChain_and_mem hp).imp fun x y h =>
    step_angle_lt h.1 (hsep x h.2.1) (hsep y h.2.2) (hno x h.2.1 y h.2.2 h.1)
  cases L with
  | nil =>
    simp only [windSum,abs_zero] at hw
    linarith [Real.pi_pos]
  | cons v L =>
    obtain ⟨hh,ht⟩ := List.isChain_cons_cons.mp hc
    have ih := wind_le q v L ht
    have hsub := abs_add_le (Complex.arg ((v-q)/(u-q))) (windSum q (v::L))
    change 2*Real.pi ≤ |Complex.arg ((v-q)/(u-q))+windSum q (v::L)| at hw
    by_contra! hn
    simp only [List.length_cons] at hn
    have hlen : (L.length:ℝ) ≤ 5 := by exact_mod_cast (show L.length ≤ 5 by omega)
    have hm := mul_le_mul_of_nonneg_right hlen (show 0 ≤ Real.pi/3 by positivity)
    linarith only [hh,ih,hsub,hw,hm]

/-- Arithmetic of the attachment count, with k₀ counting the outer walk and
each k counting all edge occurrences of one bounded face. -/
theorem attachment_bound {F : Type*} (H : Finset F) (k b : F → ℤ) (k₀ b₀ d : ℤ)
    (hk : ∀ h ∈ H, 4 ≤ k h) (hsmall : ∀ h ∈ H, k h ≤ 6 → b h = 0)
    (hlarge : ∀ h ∈ H, 7 ≤ k h → b h ≤ 2*k h-7) (hout : b₀ ≤ 2*k₀+5)
    (heuler : (∑ h ∈ H, (k h-4)) + (k₀-4) ≤ 2*d-4) (hdiam : d ≤ k₀) :
    3*((∑ h ∈ H, b h)+b₀) ≤ 13*d+15 := by
  have hp (h : F) (hh : h ∈ H) : 3*b h ≤ 7*(k h-4) := by
    by_cases hs : k h ≤ 6
    · rw [hsmall h hh hs]
      linarith [hk h hh]
    · linarith [hlarge h hh (by omega)]
  have h := Finset.sum_le_sum hp
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  linarith only [h,hout,heuler,hdiam]

/-- Numerical consequence of the packing, attachment and forest-matching bounds. -/
theorem diameter_lt_matching {D f d b m : ℝ} (hD : 11 ≤ D) (hf : 19*D+1 < f)
    (hd : d ≤ Real.pi*D) (hb : 3*b ≤ 13*d+15) (hm : f-b ≤ 5*m) : D < m := by
  have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (show 0 ≤ D by linarith)
  linarith only [hπ,hD,hf,hd,hb,hm]

#print axioms seven_le_of_winding
#print axioms attachment_bound
#print axioms diameter_lt_matching

end W57.OccupiedFace
