import FamilySpec

namespace EricksonFamily.PerfectSix

/-- Losses of a one-factorized six-vertex complete graph. -/
def Layout (n k : Nat) : Prop :=
  ∃ a b e : Nat, 4*a+5*b+6*e≤n ∧ k+a+5*b+10*e=triangle n

def gaps : List Nat := [2,4,7,8,12,13,17,19,22,24,25,29,32,33,37,38,41,42,47,48,52,57,59,62,69,70,74,82,83,87,92,96,97,101,106,107,112,122,127,139,144,157,162,172,176,181,191,192,196,212,213,234,257,281,301,306,327,436,467]
def targets : List Nat := [3,4,5,6,8,9,10,13,14,15,18,19,20,21,23,24,25,26,27,30,31,33,34,35,38,39,40,42,43,44,48,49,50,53,54,58,59,60,61,63,64,70,71,72,75,76,83,84,85,88,89,93,94,97,98,99,102,103,107,108,109,113,114,123,124,128,129,140,141,145,146,158,159,163,164,173,174,177,178,182,183,192,193,194,197,198,213,214,215,235,236,258,259,282,283,302,303,307,308,328,329,437,438,468,469]

private theorem bracket (k : Nat) :
    ∃ n r : Nat, 0<n ∧ r<n ∧ k+r=triangle n := by
  induction k with
  | zero => exact ⟨1,0,by decide,by decide,rfl⟩
  | succ k ih =>
    obtain ⟨n,r,hn,hr,eq⟩ := ih
    by_cases zero : r=0
    · refine ⟨n+1,n-1,by omega,by omega,?_⟩
      rw [triangle_succ]
      omega
    · exact ⟨n,r-1,hn,by omega,by omega⟩

theorem tail {k : Nat} (large : 667≤k) : ∃ n, Layout n k := by
  obtain ⟨n,r,hn,hr,count⟩ := bracket k
  have deep : 38≤n := by
    by_cases h : 38≤n
    · exact h
    · have prod : n*(n-1)≤37*36 := Nat.mul_le_mul (by omega) (by omega)
      unfold triangle at count
      omega
  let e := r/10
  let b := (r%10)/5
  let a := (r%10)%5
  have mass : a+5*b+10*e=r := by dsimp [a,b,e]; omega
  have smallA : a≤4 := by dsimp [a]; omega
  have smallB : b≤1 := by dsimp [b]; omega
  exact ⟨n,a,b,e,by omega,by omega⟩

/-- Each positive row below 667 encodes 128*n+8*a+b. The remaining count is forced. -/
private def witnesses : Array Nat := #[
  0,256,0,384,0,520,512,0,0,648,640,896,0,0,776,768,897,0,1024,0,904,896,0,1025,
  0,0,1040,1032,1024,0,1161,1153,0,0,1168,1160,1152,0,0,1289,1281,0,0,1296,1288,1280,1536,0,
  0,1417,1409,1537,0,1424,1416,1408,1536,0,1664,0,1545,1537,0,1560,1552,1544,1536,1672,1664,0,0,1681,
  1673,1665,0,1688,1680,1672,1664,1808,1800,1792,0,0,1809,1801,1793,0,1816,1808,1800,1792,0,1936,1928,1920,
  0,0,1937,1929,1921,0,1944,1936,1928,1920,0,0,2064,2056,2048,2177,0,2065,2057,2049,2080,2072,2064,2056,
  2048,2177,0,2304,2192,2184,2176,0,2201,2193,2185,2177,2208,2200,2192,2184,2176,2313,2305,0,2328,2320,2312,2304,
  0,2329,2321,2313,2305,2336,2328,2320,2312,2304,2449,2441,2433,0,2456,2448,2440,2432,0,2457,2449,2441,2433,2464,
  2456,2448,2440,2432,0,2577,2569,2561,0,2584,2576,2568,2560,0,2585,2577,2569,2561,2592,2584,2576,2568,2560,0,
  0,2705,2697,2689,0,2712,2704,2696,2688,2721,2713,2705,2697,2689,2720,2712,2704,2696,2688,2816,0,0,2833,2825,
  2817,2848,2840,2832,2824,2816,2849,2841,2833,2825,2817,2848,2840,2832,2824,2816,2952,2944,0,2969,2961,2953,2945,2976,
  2968,2960,2952,2944,2977,2969,2961,2953,2945,2976,2968,2960,2952,2944,3088,3080,3072,0,3097,3089,3081,3073,3104,3096,
  3088,3080,3072,3105,3097,3089,3081,3073,3104,3096,3088,3080,3072,3224,3216,3208,3200,0,3225,3217,3209,3201,3232,3224,
  3216,3208,3200,3233,3225,3217,3209,3201,3232,3224,3216,3208,3200,0,3352,3344,3336,3328,0,3353,3345,3337,3329,3360,
  3352,3344,3336,3328,3361,3353,3345,3337,3329,3360,3352,3344,3336,3328,3457,0,3480,3472,3464,3456,3489,3481,3473,3465,
  3457,3488,3480,3472,3464,3456,3489,3481,3473,3465,3457,3488,3480,3472,3464,3456,3593,3585,3616,3608,3600,3592,3584,3617,
  3609,3601,3593,3585,3616,3608,3600,3592,3584,3617,3609,3601,3593,3585,3616,3608,3600,3592,3584,3729,3721,3713,3744,3736,
  3728,3720,3712,3745,3737,3729,3721,3713,3744,3736,3728,3720,3712,3745,3737,3729,3721,3713,3744,3736,3728,3720,3712,3865,
  3857,3849,3841,3872,3864,3856,3848,3840,3873,3865,3857,3849,3841,3872,3864,3856,3848,3840,3873,3865,3857,3849,3841,3872,
  3864,3856,3848,3840,0,3993,3985,3977,3969,4000,3992,3984,3976,3968,4001,3993,3985,3977,3969,4000,3992,3984,3976,3968,
  4001,3993,3985,3977,3969,4000,3992,3984,3976,3968,4096,0,4121,4113,4105,4097,4128,4120,4112,4104,4096,4129,4121,4113,
  4105,4097,4128,4120,4112,4104,4096,4129,4121,4113,4105,4097,4128,4120,4112,4104,4096,4232,4224,4257,4249,4241,4233,4225,
  4256,4248,4240,4232,4224,4257,4249,4241,4233,4225,4256,4248,4240,4232,4224,4257,4249,4241,4233,4225,4256,4248,4240,4232,
  4224,4368,4360,4352,4385,4377,4369,4361,4353,4384,4376,4368,4360,4352,4385,4377,4369,4361,4353,4384,4376,4368,4360,4352,
  4385,4377,4369,4361,4353,4384,4376,4368,4360,4352,4504,4496,4488,4480,4513,4505,4497,4489,4481,4512,4504,4496,4488,4480,
  4513,4505,4497,4489,4481,4512,4504,4496,4488,4480,4513,4505,4497,4489,4481,4512,4504,4496,4488,4480,4640,4632,4624,4616,
  4608,4641,4633,4625,4617,4609,4640,4632,4624,4616,4608,4641,4633,4625,4617,4609,4640,4632,4624,4616,4608,4641,4633,4625,
  4617,4609,4640,4632,4624,4616,4608,4737,4768,4760,4752,4744,4736,4769,4761,4753,4745,4737,4768,4760,4752,4744,4736,4769,
  4761,4753,4745,4737,4768,4760,4752,4744,4736,4769,4761,4753,4745,4737,4768,4760,4752,4744,4736]

private def sixCount (n k a b : Nat) : Nat := (triangle n-(k+a+5*b))/10
private def good (n k a b : Nat) : Bool :=
  let e := sixCount n k a b
  decide (4*a+5*b+6*e≤n ∧ k+a+5*b+10*e=triangle n)

private def actual (k : Nat) : Bool :=
  let w := witnesses[k]!
  good (w/128) k (w/8%16) (w%8)

private def missing (k : Nat) : Bool :=
  (List.range 33).all (fun n => (List.range 9).all (fun a =>
    (List.range 7).all (fun b => !good n k a b)))

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem certified : (List.range 667).all (fun k => gaps.contains k || actual k)=true := by
  decide +kernel

private theorem excluded : gaps.all missing=true := by decide +kernel

private theorem bounded : gaps.all (fun k => decide (k≤467))=true := by decide +kernel

private theorem not_gap {n k : Nat} (data : Layout n k) : k∉gaps := by
  intro hk
  have small : k≤467 := of_decide_eq_true (List.all_eq_true.mp bounded k hk)
  obtain ⟨a,b,e,cap,total⟩ := data
  have ord : n<33 := by
    by_cases o : n<33
    · exact o
    · have prod := Nat.mul_le_mul_left n (show 32≤n-1 by omega)
      rw [Nat.mul_comm n 32] at prod
      unfold triangle at total
      omega
  have ha : a<9 := by omega
  have hb : b<7 := by omega
  have allN := List.all_eq_true.mp excluded k hk
  have allA := List.all_eq_true.mp allN n (List.mem_range.mpr ord)
  have allB := List.all_eq_true.mp allA a (List.mem_range.mpr ha)
  have off := List.all_eq_true.mp allB b (List.mem_range.mpr hb)
  have fixed : sixCount n k a b=e := by unfold sixCount; omega
  have on : good n k a b=true := by simp [good,fixed,cap,total]
  simp [on] at off

theorem classification (k : Nat) : (∃ n, Layout n k) ↔ k∉gaps := by
  constructor
  · rintro ⟨n,h⟩
    exact not_gap h
  · intro hk
    by_cases big : 667≤k
    · exact tail big
    · have check := List.all_eq_true.mp certified k (List.mem_range.mpr (show k<667 by omega))
      have ok : actual k=true := by simpa [hk] using check
      let w := witnesses[k]!
      let n := w/128
      let a := w/8%16
      let b := w%8
      let e := sixCount n k a b
      have sound : 4*a+5*b+6*e≤n ∧ k+a+5*b+10*e=triangle n := of_decide_eq_true ok
      exact ⟨n,a,b,e,sound⟩

theorem shifted_iff (m : Nat) : m∈targets ↔ ∃ j∈gaps, m=j+1 ∨ m=j+2 := by
  constructor
  · intro hm
    have tested : targets.all (fun v => gaps.any (fun j => decide (v=j+1 ∨ v=j+2)))=true := by decide +kernel
    obtain ⟨j,hj,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp tested m hm)
    exact ⟨j,hj,of_decide_eq_true ok⟩
  · rintro ⟨j,hj,eq⟩
    have tested : gaps.all (fun v => decide (v+1∈targets ∧ v+2∈targets))=true := by decide +kernel
    obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp tested j hj)
    rcases eq with rfl | rfl
    · exact h1
    · exact h2

theorem counts : gaps.length=59 ∧ targets.length=105 := by decide
theorem sharp : ¬∃ n, Layout n 467 := fun h => (classification _).mp h (by decide +kernel)
theorem from_468 {k : Nat} (hk : 468≤k) : ∃ n, Layout n k := by
  apply (classification k).mpr
  intro h
  have bound := of_decide_eq_true (List.all_eq_true.mp bounded k h)
  omega

#print axioms classification
end EricksonFamily.PerfectSix
