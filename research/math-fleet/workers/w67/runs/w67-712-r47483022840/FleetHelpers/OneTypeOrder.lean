import Mathlib

namespace FleetHelpers.OneTypeOrder

noncomputable section

open scoped BigOperators

abbrev Cells := List (ℝ × Bool)

def total : Cells → ℝ
  | [] => 0
  | (w,_) :: xs => w+total xs

def flagged : Cells → ℝ
  | [] => 0
  | (w,true) :: xs => w+flagged xs
  | (_,false) :: xs => flagged xs

def inversions : Cells → ℝ
  | [] => 0
  | (w,true) :: xs => w*(total xs-flagged xs)+inversions xs
  | (_,false) :: xs => inversions xs

def linearMoment : Cells → ℝ
  | [] => 0
  | (w,true) :: xs => w*(w+2*total xs)+linearMoment xs
  | (_,false) :: xs => linearMoment xs

theorem inversion_moment (xs : Cells) :
    (flagged xs)^2+2*inversions xs=linearMoment xs := by
  induction xs with
  | nil => norm_num [flagged,inversions,linearMoment]
  | cons a tail ih =>
    rcases a with ⟨w,b⟩
    cases b <;> simp only [flagged,inversions,linearMoment] <;> nlinarith only [ih]

theorem prefix_small (K l s inv : ℝ) (hK : K ≤ 6) (hl : 0 ≤ l) (hs : 0 ≤ s) :
    3*l^2 + K*(l*s+(s^2+2*inv)/2) ≤ 3*(l+s)^2+K*inv := by
  have h := mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg hl hs)
  have k := mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg s)
  nlinarith only [h,k]

theorem prefix_large (K s c inv : ℝ) (hK : 0 ≤ K) (hk6 : K ≤ 6)
    (hs : 0 ≤ s) (hc : 0 ≤ c) :
    K*(s^2+2*inv)/2 ≤ 3*(max (s-c) 0)^2+K*(inv+s*c) := by
  have h : s^2 ≤ (max (s-c) 0)^2+2*s*c := by
    by_cases hd : c ≤ s
    · rw [max_eq_left (sub_nonneg.mpr hd)]
      nlinarith only [sq_nonneg c]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hd))]
      nlinarith only [mul_nonneg hs (sub_nonneg.mpr (le_of_not_ge hd)),mul_nonneg hs hc]
  have hm := mul_le_mul_of_nonneg_left h hK
  have hh := mul_nonneg (sub_nonneg.mpr hk6) (sq_nonneg (max (s-c) 0))
  nlinarith only [hm,hh]

theorem pointwise_variance (z V : ℝ) (hz : 0 ≤ z) :
    z-z^2/12 ≤ 3*(max (1-V) 0)^2+z*V := by
  by_cases hv : V ≤ 1
  · rw [max_eq_left (sub_nonneg.mpr hv)]
    nlinarith only [sq_nonneg (V-1+z/6)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hv))]
    nlinarith only [mul_nonneg hz (sub_nonneg.mpr (le_of_not_ge hv)),sq_nonneg z]

def pointValue (K u : ℝ) : ℝ := K*(1-u)-K^2*(1-u)^2/12

def primitive (K S : ℝ) : ℝ := K*(S-S^2/2)-K^2*(S-S^2+S^3/3)/12

theorem cell_midpoint (K s w : ℝ) :
    w*pointValue K (s+w/2) = primitive K (s+w)-primitive K s+K^2*w^3/144 := by
  unfold pointValue primitive
  ring

theorem tail_bound (K S : ℝ) (hs : S ≤ 1) :
    primitive K 1-primitive K S ≤ (K/2)*(1-S)^2 := by
  have h := mul_nonneg (sq_nonneg K) (pow_nonneg (sub_nonneg.mpr hs) 3)
  unfold primitive
  nlinarith only [h]

theorem full_interval (K : ℝ) : primitive K 1 = K/2-K^2/36 := by
  unfold primitive
  ring

theorem sharp_constant : primitive (9-3*Real.sqrt 5) 1 = 1 := by
  rw [full_interval]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  nlinarith only [h]

theorem rational_threshold : 1 < primitive (23/10) 1 := by
  rw [full_interval]
  norm_num

theorem small_parts (L : ℝ) (h1 : 1 ≤ L) (h2 : L ≤ 2) :
    3/2 ≤ 3*L*(1-L/4)^2 := by
  have hc : L^2-6*L+4 ≤ 0 := by
    have h := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    nlinarith only [h,h1]
  have h := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h2) hc
  nlinarith only [h]

theorem finite_sharp_sum (K N : ℝ) (n : ℕ) :
    6*(∑ j ∈ Finset.range n, (12*N*(K*(j:ℝ)+3)-(K*(j:ℝ)+3)^2)) =
      -K^2*(n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1) +
      (36*N*K-18*K)*(n:ℝ)*((n:ℝ)-1)+(216*N-54)*(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith only [ih]

theorem explicit_fifteen_value :
    (8:ℝ)/9 + (5/3)/15 - (11/36)/15^2 = 8089/8100 ∧ (8089:ℝ)/8100 < 1 := by
  constructor <;> norm_num

end

end FleetHelpers.OneTypeOrder
