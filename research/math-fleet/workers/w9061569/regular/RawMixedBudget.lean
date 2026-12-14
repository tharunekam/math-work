import Mathlib

namespace Erdos552

theorem raw_mixed_domain (tau E e : ℝ) (he : 0 ≤ e)
    (hE : E ≤ 9/40)
    (h : (9/20)*(tau-943/1350)^2 + (41209/390625)*e ≤ E-2591/12500) :
    tau < 1 := by
  by_contra! ht
  nlinarith only [hE, h, he, mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ tau+1-2*(943/1350) by linarith)]

theorem raw_mixed_defect_floor (a u b : ℝ)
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

theorem raw_mixed_distance (lo hi tau c : ℝ) (hl : lo ≤ tau) (hh : tau ≤ hi) :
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

theorem raw_mixed_caps (n u u0 u1 defect0 e tau E Emax lo hi : ℝ)
    (hn : 0 ≤ n) (h0 : u0 ≤ u) (h1 : u ≤ u1)
    (hd : defect0 ≤ u*(1-u))
    (htl : lo ≤ tau) (hth : tau ≤ hi)
    (hEl : 2591/12500 ≤ E) (hEh : E ≤ Emax)
    (hl : (1-u)*n ≤ 1-tau+E)
    (hh : u*n ≤ tau-E)
    (he : u*(1-u)*n ≤ e) :
    (1-u1)*n ≤ 1-lo+Emax ∧
    defect0*n ≤ e ∧ u0*n ≤ hi-2591/12500 := by
  constructor
  · nlinarith only [hl,htl,hEh,mul_nonneg (sub_nonneg.mpr h1) hn]
  constructor
  · nlinarith only [he,mul_nonneg (sub_nonneg.mpr hd) hn]
  · nlinarith only [hh,hth,hEl,mul_nonneg (sub_nonneg.mpr h0) hn]

theorem raw_mixed_cell_contradiction (tau n b k u0 v0 cap hi : ℝ)
    (hn : 0 ≤ n) (_hother : 0 ≤ 1-n-b) (hb : b ≤ k) (hc : n ≤ cap)
    (huv : u0 ≤ v0) (hv : 0 ≤ v0)
    (hraw : u0*n+v0*(1-n-b) ≤ tau) (ht : tau ≤ hi)
    (hcert : hi < v0*(1-k)-(v0-u0)*cap) : False := by
  nlinarith only [hraw,ht,hcert,mul_nonneg (sub_nonneg.mpr hb) hv,
    mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hc)]

def rawMixedCell (E k r0 r1 lo hi : ℚ) : Bool :=
  let u0 := 4*r0^2
  let u1 := 4*r1^2
  let v0 := 4*(1-r1)^2
  let d0 := min (u0*(1-u0)) (u1*(1-u1))
  let dist := max 0 (max (lo-943/1350) (943/1350-hi))
  let budget := E-2591/12500-(9/20)*dist^2
  if budget < 0 then true else
    let cap1 := if u1 < 1 then (1-lo+E)/(1-u1) else 1
    let cap2 := if 0 < d0 then budget/(41209/390625)/d0 else 1
    let cap3 := if 0 < u0 then (hi-2591/12500)/u0 else 1
    let cap := min 1 (min cap1 (min cap2 cap3))
    decide (hi < v0*(1-k)-(v0-u0)*cap)

def rawMixedCover (fuel : ℕ) (E k r0 r1 lo hi : ℚ) : Bool :=
  if rawMixedCell E k r0 r1 lo hi then true else
    match fuel with
    | 0 => false
    | f+1 =>
        let r := (r0+r1)/2
        let t := (lo+hi)/2
        rawMixedCover f E k r0 r lo t &&
        rawMixedCover f E k r0 r t hi &&
        rawMixedCover f E k r r1 lo t &&
        rawMixedCover f E k r r1 t hi

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem raw_mixed_certificate_220 :
    rawMixedCover 7 (11/50) (7/100) 0 (1/2) (1/2) 1 = true := by decide +kernel

theorem raw_mixed_certificate_223 :
    rawMixedCover 8 (223/1000) (3/100) 0 (1/2) (1/2) 1 = true := by decide +kernel

theorem raw_mixed_certificate_224 :
    rawMixedCover 8 (28/125) (3/200) 0 (1/2) (1/2) 1 = true := by decide +kernel

theorem raw_mixed_certificate_225 :
    rawMixedCover 11 (9/40) (1/250) 0 (1/2) (1/2) 1 = true := by decide +kernel

end Erdos552

#print axioms Erdos552.raw_mixed_domain
#print axioms Erdos552.raw_mixed_defect_floor
#print axioms Erdos552.raw_mixed_distance
#print axioms Erdos552.raw_mixed_caps
#print axioms Erdos552.raw_mixed_cell_contradiction
#print axioms Erdos552.raw_mixed_certificate_220
#print axioms Erdos552.raw_mixed_certificate_223
#print axioms Erdos552.raw_mixed_certificate_224
#print axioms Erdos552.raw_mixed_certificate_225
