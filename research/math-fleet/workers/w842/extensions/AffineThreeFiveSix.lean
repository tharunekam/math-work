import FamilySpec

namespace EricksonFamily.AffineThreeFiveSix

/-- Losses in the three-point monochrome block and the five- and six-point
direction colorings over the field of three elements. -/
def Layout (n k : Nat) : Prop :=
  ∃ a b e : Nat, 3*a+5*b+6*e≤n ∧ k+2*a+6*b+11*e=triangle n

def gaps : List Nat := [2,5,7,12,14,16,18,27,29,31,35,40,46,48,50,52,57,59,71,73,75,82,84,100,111,144,183,222]
def targets : List Nat := [3,4,6,7,8,9,13,14,15,16,17,18,19,20,28,29,30,31,32,33,36,37,41,42,47,48,49,50,51,52,53,54,58,59,60,61,72,73,74,75,76,77,83,84,85,86,101,102,112,113,145,146,184,185,223,224]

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

private theorem even_coins {u : Nat} (small : u≤20) (even : u%2=0) :
    ∃ a b : Nat, 2*a+6*b=u ∧ 19*b+21*a≤80 := by
  have vals : u=0 ∨ u=2 ∨ u=4 ∨ u=6 ∨ u=8 ∨ u=10 ∨ u=12 ∨ u=14 ∨ u=16 ∨ u=18 ∨ u=20 := by omega
  rcases vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,0,by decide,by decide⟩
  · exact ⟨1,0,by decide,by decide⟩
  · exact ⟨2,0,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide⟩
  · exact ⟨1,1,by decide,by decide⟩
  · exact ⟨2,1,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide⟩
  · exact ⟨1,2,by decide,by decide⟩
  · exact ⟨2,2,by decide,by decide⟩
  · exact ⟨0,3,by decide,by decide⟩
  · exact ⟨1,3,by decide,by decide⟩

private theorem split_loss {r : Nat} (good : r%2=0 ∨ 11≤r) :
    ∃ e u : Nat, 11*e+u=r ∧ u≤20 ∧ u%2=0 := by
  let q := r/11
  let u := r%11
  have count : 11*q+u=r := by dsimp [q,u]; omega
  have small : u≤10 := by dsimp [u]; omega
  by_cases even : u%2=0
  · exact ⟨q,u,count,by omega,even⟩
  have pos : 0<q := by omega
  refine ⟨q-1,u+11,?_,?_,?_⟩ <;> omega

private theorem place {k r n : Nat} (good : r%2=0 ∨ 11≤r)
    (room : 6*r+80≤11*n) (count : k+r=triangle n) : Layout n k := by
  obtain ⟨e,u,parts,small,even⟩ := split_loss good
  obtain ⟨a,b,groups,overhead⟩ := even_coins small even
  exact ⟨a,b,e,by omega,by omega⟩

theorem tail {k : Nat} (large : 277≤k) : ∃ n, Layout n k := by
  obtain ⟨n,r,hn,hr,count⟩ := bracket k
  have deep : 25≤n := by
    by_cases h : 25≤n
    · exact h
    · have prod : n*(n-1)≤24*23 := Nat.mul_le_mul (by omega) (by omega)
      unfold triangle at count
      omega
  by_cases good : r%2=0 ∨ 11≤r
  · exact ⟨n,place good (by omega) count⟩
  have small : r≤9 := by omega
  have next : k+(r+n)=triangle (n+1) := by rw [triangle_succ]; omega
  exact ⟨n+1,place (Or.inr (by omega)) (by omega) next⟩

/-- Each positive row below 277 encodes 128*n+8*a+b. The remaining count is forced. -/
private def witnesses : Array Nat := #[
  0,256,0,384,520,0,512,0,648,769,640,784,0,776,0,768,0,912,0,904,1033,896,1025,1160,
  1040,1152,1032,0,1024,0,1153,0,1168,1282,1160,0,1152,1289,1409,1281,0,1296,1416,1288,1408,1280,0,1417,
  0,1409,0,1424,0,1416,1538,1408,1553,0,1545,0,1537,1665,1552,1680,1544,1672,1536,1664,1681,1792,1673,0,
  1665,0,1680,0,1672,1802,1664,1794,1792,1809,0,1801,0,1793,1929,1808,1921,1800,1936,1792,1928,1922,1920,1937,
  2056,1929,2048,1921,0,1936,2051,1928,2066,1920,2058,2056,2050,2048,2065,0,2057,2178,2049,2193,2064,2185,2056,2177,
  2048,2192,2186,2184,2178,2176,2193,2320,2185,2312,2177,2304,2192,2315,2184,2307,2176,2322,2320,2314,2312,2306,2304,2321,
  0,2313,2442,2305,2434,2320,2449,2312,2441,2304,2433,2450,2448,2442,2440,2434,2432,2449,2561,2441,2576,2433,2564,2448,
  2560,2440,2571,2432,2563,2561,2578,2576,2570,2568,2562,2560,2577,2691,2569,0,2561,2698,2576,2690,2568,2705,2560,2697,
  2691,2689,2706,2704,2698,2696,2690,2688,2705,2825,2697,2817,2689,2832,2704,2820,2696,2816,2688,2827,2825,2819,2817,2834,
  2832,2826,2824,2818,2816,2833,0,2825,2947,2817,2962,2832,2954,2824,2946,2816,2961,2955,2953,2947,2945,2962,2960,2954,
  2952,2946,2944,2961,3089,2953,3081,2945,3073,2960,3084,2952,3076,2944,3072,3089,3083,3081,3075,3073,3090,3088,3082,3080,
  3074,3072,3089,3200,3081,3211,3073,3203,3088,3218,3080,3210,3072]

private def sixCount (n k a b : Nat) : Nat := (triangle n-(k+2*a+6*b))/11
private def good (n k a b : Nat) : Bool :=
  let e := sixCount n k a b
  decide (3*a+5*b+6*e≤n ∧ k+2*a+6*b+11*e=triangle n)

private def actual (k : Nat) : Bool :=
  let w := witnesses[k]!
  good (w/128) k (w/8%16) (w%8)

private def missing (k : Nat) : Bool :=
  (List.range 24).all (fun n => (List.range 8).all (fun a =>
    (List.range 5).all (fun b => !good n k a b)))

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem certified : (List.range 277).all (fun k => gaps.contains k || actual k)=true := by
  decide +kernel

private theorem excluded : gaps.all missing=true := by decide +kernel

private theorem bounded : gaps.all (fun k => decide (k≤222))=true := by decide +kernel

private theorem not_gap {n k : Nat} (data : Layout n k) : k∉gaps := by
  intro hk
  have small : k≤222 := of_decide_eq_true (List.all_eq_true.mp bounded k hk)
  obtain ⟨a,b,e,cap,total⟩ := data
  have ord : n<24 := by
    by_cases o : n<24
    · exact o
    · have prod := Nat.mul_le_mul_left n (show 23≤n-1 by omega)
      rw [Nat.mul_comm n 23] at prod
      unfold triangle at total
      omega
  have ha : a<8 := by omega
  have hb : b<5 := by omega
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
    by_cases big : 277≤k
    · exact tail big
    · have check := List.all_eq_true.mp certified k (List.mem_range.mpr (show k<277 by omega))
      have ok : actual k=true := by simpa [hk] using check
      let w := witnesses[k]!
      let n := w/128
      let a := w/8%16
      let b := w%8
      let e := sixCount n k a b
      have sound : 3*a+5*b+6*e≤n ∧ k+2*a+6*b+11*e=triangle n := of_decide_eq_true ok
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

theorem counts : gaps.length=28 ∧ targets.length=56 := by decide
theorem sharp : ¬∃ n, Layout n 222 := fun h => (classification _).mp h (by decide +kernel)
theorem from_223 {k : Nat} (hk : 223≤k) : ∃ n, Layout n k := by
  apply (classification k).mpr
  intro h
  have bound := of_decide_eq_true (List.all_eq_true.mp bounded k h)
  omega

#print axioms classification
end EricksonFamily.AffineThreeFiveSix
