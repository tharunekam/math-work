import Mathlib

namespace Erdos552

structure SquareNormMixedProfile (Emax k w r tau E e n s b : ℝ) : Prop where
  n0 : 0 ≤ n
  n1 : n ≤ 1
  s0 : 0 ≤ s
  other : 0 ≤ 1-n-b
  e0 : 0 ≤ e
  Elo : 2591/12500 ≤ E
  Ehi : E ≤ Emax
  budget : (9/20)*(tau-943/1350)^2+(41209/390625)*e ≤ E-2591/12500
  clipLow : (1-4*r^2)*n ≤ 1-tau+E
  clipHigh : 4*r^2*n ≤ tau-E
  clipDef : (4*r^2)*(1-4*r^2)*n ≤ e
  raw : (4*r^2)*n+4*(1-r)^2*(1-n-b)+ (4*r+8/5)*s ≤ tau
  oneCost : (23/5-4*r*(1-r))*s ≤ E
  contrary : b ≤ k+w*s

def squareNormMixedCert {K : Type*} [Field K] [LinearOrder K]
    (Emax k w r0 r1 lo hi : K) : Prop :=
  let u0 := 4*r0^2
  let u1 := 4*r1^2
  let v0 := 4*(1-r1)^2
  let d0 := min (u0*(1-u0)) (u1*(1-u1))
  let dist := max 0 (max (lo-943/1350) (943/1350-hi))
  let budget := Emax-2591/12500-(9/20)*dist^2
  let D := 23/5-4*r1*(1-r1)
  let C := max 0 (v0*w-4*r0-8/5)
  let B := (v0*(1-k)-hi)*D-C*Emax
  let A := (v0-u0)*D
  budget < 0 ∨ B > A ∨
    (u1 < 1 ∧ (1-u1)*B > A*(1-lo+Emax)) ∨
    (0 < d0 ∧ (41209/390625)*d0*B > A*budget) ∨
    (0 < u0 ∧ u0*B > A*(hi-2591/12500))

def squareNormMixedCell (Emax k w r0 r1 lo hi : ℚ) : Bool :=
  @decide (squareNormMixedCert Emax k w r0 r1 lo hi) (by
    unfold squareNormMixedCert
    infer_instance)

def squareNormMixedCover (fuel : ℕ) (Emax k w r0 r1 lo hi : ℚ) : Bool :=
  if squareNormMixedCell Emax k w r0 r1 lo hi then true else
    match fuel with
    | 0 => false
    | f+1 =>
      let rm := (r0+r1)/2
      let tm := (lo+hi)/2
      (squareNormMixedCover f Emax k w r0 rm lo tm &&
       squareNormMixedCover f Emax k w r0 rm tm hi) &&
      (squareNormMixedCover f Emax k w rm r1 lo tm &&
       squareNormMixedCover f Emax k w rm r1 tm hi)

private theorem square_norm_defect_floor (a u b : ℝ)
    (ha : 0 ≤ a) (hau : a ≤ u) (hub : u ≤ b) (hb : b ≤ 1) :
    min (a*(1-a)) (b*(1-b)) ≤ u*(1-u) := by
  by_cases hu : u ≤ 1/2
  · have h : a*(1-a) ≤ u*(1-u) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hau)
        (show 0 ≤ 1-u-a by linarith)]
    exact (min_le_left _ _).trans h
  · have h : b*(1-b) ≤ u*(1-u) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hub)
        (show 0 ≤ b+u-1 by linarith)]
    exact (min_le_right _ _).trans h

private theorem square_norm_distance (lo hi tau c : ℝ) (hl : lo ≤ tau) (hh : tau ≤ hi) :
    (max 0 (max (lo-c) (c-hi)))^2 ≤ (tau-c)^2 := by
  have hd0 : 0 ≤ max 0 (max (lo-c) (c-hi)) := le_max_left _ _
  have hd : max 0 (max (lo-c) (c-hi)) ≤ |tau-c| := by
    apply max_le (abs_nonneg _)
    apply max_le
    · linarith [le_abs_self (tau-c)]
    · linarith [neg_le_abs (tau-c)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ |tau-c|+max 0 (max (lo-c) (c-hi)) by
      linarith [abs_nonneg (tau-c)]), sq_abs (tau-c)]

theorem square_norm_mixed_real_cell_sound (Emax k w r0 r1 lo hi r tau E e n s b : ℝ)
    (h : SquareNormMixedProfile Emax k w r tau E e n s b)
    (hR0 : 0 ≤ r0) (hR1 : r1 ≤ 1/2)
    (hr0 : r0 ≤ r) (hr1 : r ≤ r1) (ht0 : lo ≤ tau) (ht1 : tau ≤ hi)
    (hc : squareNormMixedCert Emax k w r0 r1 lo hi) : False := by
  let u := 4*r^2
  let v := 4*(1-r)^2
  let u0 := 4*r0^2
  let u1 := 4*r1^2
  let v0 := 4*(1-r1)^2
  let d0 := min (u0*(1-u0)) (u1*(1-u1))
  let dist := max 0 (max (lo-943/1350) (943/1350-hi))
  let budget := Emax-2591/12500-(9/20)*dist^2
  let D := 23/5-4*r1*(1-r1)
  let C := max 0 (v0*w-4*r0-8/5)
  let B := (v0*(1-k)-hi)*D-C*Emax
  let A := (v0-u0)*D
  have hu0 : 0 ≤ u0 := by dsimp [u0]; positivity
  have hu01 : u0 ≤ u := by
    dsimp [u0,u]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr0) (show 0 ≤ r+r0 by linarith)]
  have hu11 : u ≤ u1 := by
    dsimp [u,u1]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ r1+r by linarith)]
  have hu1 : u1 ≤ 1 := by
    dsimp [u1]
    nlinarith only [mul_nonneg (show 0 ≤ 1/2-r1 by linarith) (show 0 ≤ 1/2+r1 by linarith)]
  have hv0 : 1 ≤ v0 := by
    dsimp [v0]
    nlinarith only [mul_nonneg (show 0 ≤ 1/2-r1 by linarith) (show 0 ≤ 3/2-r1 by linarith)]
  have hv : v0 ≤ v := by
    dsimp [v0,v]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ 2-r-r1 by linarith)]
  have hA0 : 0 ≤ v0-u0 := by linarith
  have hD : 0 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (r1-1/2)]
  have hC : 0 ≤ C := le_max_left _ _
  have hC1 : v0*w-4*r0-8/5 ≤ C := le_max_right _ _
  have hA : 0 ≤ A := mul_nonneg hA0 hD
  have hDcost : D ≤ 23/5-4*r*(1-r) := by
    dsimp [D]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ 1-r1-r by linarith)]
  have hDs : D*s ≤ Emax := by
    nlinarith only [h.oneCost,h.Ehi,mul_nonneg (sub_nonneg.mpr hDcost) h.s0]
  have hraw : u*n+v*(1-n-b)+ (4*r+8/5)*s ≤ tau := h.raw
  have hraw0 : u0*n+v0*(1-n-b)+ (4*r0+8/5)*s ≤ tau := by
    nlinarith only [hraw,mul_nonneg (sub_nonneg.mpr hu01) h.n0,
      mul_nonneg (sub_nonneg.mpr hv) h.other,mul_nonneg (sub_nonneg.mpr hr0) h.s0]
  have hraw1 : v0*(1-k)-(v0-u0)*n-C*s ≤ tau := by
    nlinarith only [hraw0,mul_nonneg (show 0 ≤ v0 by linarith) (sub_nonneg.mpr h.contrary),
      mul_nonneg (sub_nonneg.mpr hC1) h.s0]
  have hB : B ≤ A*n := by
    dsimp [A,B]
    nlinarith only [mul_nonneg hD (sub_nonneg.mpr hraw1),
      mul_nonneg hC (sub_nonneg.mpr hDs),mul_nonneg hD (sub_nonneg.mpr ht1)]
  have hdist : dist^2 ≤ (tau-943/1350)^2 := square_norm_distance lo hi tau _ ht0 ht1
  have hbudget : (41209/390625)*e ≤ budget := by
    dsimp [budget]
    linarith only [h.budget,h.Ehi,hdist]
  have hcap1 : (1-u1)*n ≤ 1-lo+Emax := by
    have hl : (1-u)*n ≤ 1-tau+E := h.clipLow
    nlinarith only [hl,ht0,h.Ehi,mul_nonneg (sub_nonneg.mpr hu11) h.n0]
  have hcap2 : d0*n ≤ e := by
    have hd : d0 ≤ u*(1-u) := square_norm_defect_floor u0 u u1 hu0 hu01 hu11 hu1
    have hd' : u*(1-u)*n ≤ e := h.clipDef
    nlinarith only [hd',mul_nonneg (sub_nonneg.mpr hd) h.n0]
  have hcap3 : u0*n ≤ hi-2591/12500 := by
    have hh : u*n ≤ tau-E := h.clipHigh
    nlinarith only [hh,ht1,h.Elo,mul_nonneg (sub_nonneg.mpr hu01) h.n0]
  change budget < 0 ∨ B > A ∨
    (u1 < 1 ∧ (1-u1)*B > A*(1-lo+Emax)) ∨
    (0 < d0 ∧ (41209/390625)*d0*B > A*budget) ∨
    (0 < u0 ∧ u0*B > A*(hi-2591/12500)) at hc
  rcases hc with hbad | hbad | ⟨hden,hbad⟩ | ⟨hden,hbad⟩ | ⟨hden,hbad⟩
  · linarith only [hbad,hbudget,h.e0]
  · nlinarith only [hB,hbad,mul_nonneg hA (sub_nonneg.mpr h.n1)]
  · nlinarith only [hbad,mul_nonneg (sub_nonneg.mpr hden.le) (sub_nonneg.mpr hB),
      mul_nonneg hA (sub_nonneg.mpr hcap1)]
  · have hb2 : (41209/390625)*d0*n ≤ budget := by
      linarith only [hbudget,mul_nonneg (by norm_num : (0:ℝ) ≤ 41209/390625) (sub_nonneg.mpr hcap2)]
    nlinarith only [hbad,mul_nonneg (show 0 ≤ (41209/390625)*d0 by positivity) (sub_nonneg.mpr hB),
      mul_nonneg hA (sub_nonneg.mpr hb2)]
  · nlinarith only [hbad,mul_nonneg hden.le (sub_nonneg.mpr hB),mul_nonneg hA (sub_nonneg.mpr hcap3)]

@[norm_cast] private theorem square_norm_cast_min (a b : ℚ) :
    ((min a b : ℚ):ℝ) = min (a:ℝ) (b:ℝ) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (show (a:ℝ) ≤ (b:ℝ) by exact_mod_cast h)]
  · have hh : b ≤ a := le_of_not_ge h
    rw [min_eq_right hh, min_eq_right (show (b:ℝ) ≤ (a:ℝ) by exact_mod_cast hh)]

@[norm_cast] private theorem square_norm_cast_max (a b : ℚ) :
    ((max a b : ℚ):ℝ) = max (a:ℝ) (b:ℝ) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (show (a:ℝ) ≤ (b:ℝ) by exact_mod_cast h)]
  · have hh : b ≤ a := le_of_not_ge h
    rw [max_eq_left hh, max_eq_left (show (b:ℝ) ≤ (a:ℝ) by exact_mod_cast hh)]

private theorem square_norm_cast_lt (a b : ℚ) (h : a < b) :
    (a:ℝ) < (b:ℝ) := by exact_mod_cast h

private theorem square_norm_half_cast (a : ℚ) (h : a ≤ 1/2) :
    (a:ℝ) ≤ 1/2 := by
  have hh : (a:ℝ) ≤ ((1/2:ℚ):ℝ) := by exact_mod_cast h
  push_cast at hh
  exact hh

theorem square_norm_mixed_cell_cast (Emax k w r0 r1 lo hi : ℚ)
    (hc : squareNormMixedCell Emax k w r0 r1 lo hi = true) :
    squareNormMixedCert (Emax:ℝ) (k:ℝ) (w:ℝ) (r0:ℝ) (r1:ℝ) (lo:ℝ) (hi:ℝ) := by
  have hh : squareNormMixedCert Emax k w r0 r1 lo hi := by
    letI : Decidable (squareNormMixedCert Emax k w r0 r1 lo hi) := by
      unfold squareNormMixedCert
      infer_instance
    unfold squareNormMixedCell at hc
    exact of_decide_eq_true hc
  dsimp [squareNormMixedCert] at hh ⊢
  rcases hh with h | h | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · left
    (have h' := square_norm_cast_lt _ _ h; push_cast [square_norm_cast_min, square_norm_cast_max] at h'; exact h')
  · right; left
    (have h' := square_norm_cast_lt _ _ h; push_cast [square_norm_cast_min, square_norm_cast_max] at h'; exact h')
  · right; right; left
    constructor
    · (have h' := square_norm_cast_lt _ _ h1; push_cast [square_norm_cast_min, square_norm_cast_max] at h'; exact h')
    · (have h' := square_norm_cast_lt _ _ h2; push_cast [square_norm_cast_min, square_norm_cast_max] at h'; exact h')
  · right; right; right; left
    constructor
    · (have h' := square_norm_cast_lt _ _ h1; push_cast [square_norm_cast_min, square_norm_cast_max] at h'; exact h')
    · (have h' := square_norm_cast_lt _ _ h2; push_cast [square_norm_cast_min, square_norm_cast_max] at h'; exact h')
  · right; right; right; right
    constructor
    · (have h' := square_norm_cast_lt _ _ h1; push_cast [square_norm_cast_min, square_norm_cast_max] at h'; exact h')
    · (have h' := square_norm_cast_lt _ _ h2; push_cast [square_norm_cast_min, square_norm_cast_max] at h'; exact h')

theorem square_norm_mixed_cover_sound (fuel : ℕ) (Emax k w r0 r1 lo hi : ℚ)
    (r tau E e n s b : ℝ)
    (h : SquareNormMixedProfile (Emax:ℝ) (k:ℝ) (w:ℝ) r tau E e n s b)
    (hR0 : 0 ≤ r0) (hR1 : r1 ≤ 1/2)
    (hr0 : (r0:ℝ) ≤ r) (hr1 : r ≤ (r1:ℝ))
    (ht0 : (lo:ℝ) ≤ tau) (ht1 : tau ≤ (hi:ℝ))
    (hc : squareNormMixedCover fuel Emax k w r0 r1 lo hi = true) : False := by
  induction fuel generalizing r0 r1 lo hi with
  | zero =>
    by_cases hcell : squareNormMixedCell Emax k w r0 r1 lo hi = true
    · exact square_norm_mixed_real_cell_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
        (by exact_mod_cast hR0) (square_norm_half_cast _ hR1) hr0 hr1 ht0 ht1
        (square_norm_mixed_cell_cast _ _ _ _ _ _ _ hcell)
    · rw [squareNormMixedCover, if_neg hcell] at hc
      contradiction
  | succ f ih =>
    by_cases hcell : squareNormMixedCell Emax k w r0 r1 lo hi = true
    · exact square_norm_mixed_real_cell_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
        (by exact_mod_cast hR0) (square_norm_half_cast _ hR1) hr0 hr1 ht0 ht1
        (square_norm_mixed_cell_cast _ _ _ _ _ _ _ hcell)
    · let rm := (r0+r1)/2
      let tm := (lo+hi)/2
      have hh : (squareNormMixedCover f Emax k w r0 rm lo tm = true ∧
          squareNormMixedCover f Emax k w r0 rm tm hi = true) ∧
          (squareNormMixedCover f Emax k w rm r1 lo tm = true ∧
          squareNormMixedCover f Emax k w rm r1 tm hi = true) := by
        rw [squareNormMixedCover, if_neg hcell] at hc
        simpa only [rm,tm,Bool.and_eq_true] using hc
      have hrr : r0 ≤ r1 := by exact_mod_cast hr0.trans hr1
      have hm0 : 0 ≤ rm := by dsimp [rm]; linarith
      have hm1 : rm ≤ 1/2 := by dsimp [rm]; linarith
      rcases le_total r (rm:ℝ) with hrl | hrh <;>
        rcases le_total tau (tm:ℝ) with htl | hth
      · exact ih r0 rm lo tm hR0 hm1 hr0 hrl ht0 htl hh.1.1
      · exact ih r0 rm tm hi hR0 hm1 hr0 hrl hth ht1 hh.1.2
      · exact ih rm r1 lo tm hm0 hR1 hrh hr1 ht0 htl hh.2.1
      · exact ih rm r1 tm hi hm0 hR1 hrh hr1 hth ht1 hh.2.2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem square_norm_mixed_certificate_225 :
    squareNormMixedCover 11 (9/40) (1/250) 1 0 (1/2) (1/2) 1 = true := by decide +kernel

theorem square_norm_mixed_certificate_223 :
    squareNormMixedCover 8 (223/1000) (3/100) 1 0 (1/2) (1/2) 1 = true := by decide +kernel

theorem square_norm_mixed_certificate_220 :
    squareNormMixedCover 7 (11/50) (13/200) 1 0 (1/2) (1/2) 1 = true := by decide +kernel

theorem square_norm_mixed_exclusion_225 (r tau E e n s b : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1/2) (ht0 : 1/2 ≤ tau) (ht1 : tau ≤ 1)
    (h : SquareNormMixedProfile (9/40) (1/250) 1 r tau E e n s b) : False := by
  apply square_norm_mixed_cover_sound 11 (9/40) (1/250) 1 0 (1/2) (1/2) 1 r tau E e n s b
  · simpa using h
  · norm_num
  · norm_num
  · simpa using hr0
  · simpa using hr1
  · simpa using ht0
  · simpa using ht1
  · exact square_norm_mixed_certificate_225

theorem square_norm_mixed_exclusion_223 (r tau E e n s b : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1/2) (ht0 : 1/2 ≤ tau) (ht1 : tau ≤ 1)
    (h : SquareNormMixedProfile (223/1000) (3/100) 1 r tau E e n s b) : False := by
  apply square_norm_mixed_cover_sound 8 (223/1000) (3/100) 1 0 (1/2) (1/2) 1 r tau E e n s b
  · simpa using h
  · norm_num
  · norm_num
  · simpa using hr0
  · simpa using hr1
  · simpa using ht0
  · simpa using ht1
  · exact square_norm_mixed_certificate_223

theorem square_norm_mixed_exclusion_220 (r tau E e n s b : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1/2) (ht0 : 1/2 ≤ tau) (ht1 : tau ≤ 1)
    (h : SquareNormMixedProfile (11/50) (13/200) 1 r tau E e n s b) : False := by
  apply square_norm_mixed_cover_sound 7 (11/50) (13/200) 1 0 (1/2) (1/2) 1 r tau E e n s b
  · simpa using h
  · norm_num
  · norm_num
  · simpa using hr0
  · simpa using hr1
  · simpa using ht0
  · simpa using ht1
  · exact square_norm_mixed_certificate_220

end Erdos552

#print axioms Erdos552.square_norm_mixed_real_cell_sound
#print axioms Erdos552.square_norm_mixed_cell_cast
#print axioms Erdos552.square_norm_mixed_cover_sound
#print axioms Erdos552.square_norm_mixed_certificate_225
#print axioms Erdos552.square_norm_mixed_certificate_223
#print axioms Erdos552.square_norm_mixed_certificate_220
#print axioms Erdos552.square_norm_mixed_exclusion_225
#print axioms Erdos552.square_norm_mixed_exclusion_223
#print axioms Erdos552.square_norm_mixed_exclusion_220
