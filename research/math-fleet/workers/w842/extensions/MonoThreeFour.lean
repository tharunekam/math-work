import FamilySpec

namespace EricksonFamily.MonoThreeFour

/-- Monochromatic triangles and four-cliques, with private colors on all cross edges. -/
def Layout (n k : Nat) : Prop :=
  ∃ a b : Nat, 3*a+4*b≤n ∧ k+2*a+5*b=triangle n

def gaps : List Nat := [2,7,9,12,20,22,25,27,33,37,42,44,47,52,65,75,92,102,104,117,135,150,187,230,250,297,432]
def targets : List Nat := [3,4,8,9,10,11,13,14,21,22,23,24,26,27,28,29,34,35,38,39,43,44,45,46,48,49,53,54,66,67,76,77,93,94,103,104,105,106,118,119,136,137,151,152,188,189,231,232,251,252,298,299,433,434]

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

private theorem coins {r : Nat} (hr : 4≤r) :
    ∃ a b : Nat, a≤4 ∧ 2*a+5*b=r := by
  have cases' : r%5=0 ∨ r%5=1 ∨ r%5=2 ∨ r%5=3 ∨ r%5=4 := by omega
  rcases cases' with h | h | h | h | h
  · exact ⟨0,r/5,by decide,by omega⟩
  · exact ⟨3,r/5-1,by decide,by omega⟩
  · exact ⟨1,r/5,by decide,by omega⟩
  · exact ⟨4,r/5-1,by decide,by omega⟩
  · exact ⟨2,r/5,by decide,by omega⟩

private theorem place {k r n : Nat} (hr : 4≤r) (room : 4*r+28≤5*n)
    (count : k+r=triangle n) : Layout n k := by
  obtain ⟨a,b,ha,h⟩ := coins hr
  exact ⟨a,b,by omega,by omega⟩

theorem tail {k : Nat} (large : 562≤k) : ∃ n, Layout n k := by
  obtain ⟨n,r,hn,hr,count⟩ := bracket k
  have deep : 35≤n := by
    by_cases h : 35≤n
    · exact h
    · have prod : n*(n-1) ≤ 34*33 := Nat.mul_le_mul (by omega) (by omega)
      unfold triangle at count
      omega
  by_cases many : 4≤r
  · exact ⟨n,place many (by omega) count⟩
  by_cases zero : r=0
  · exact ⟨n,0,0,by omega,by omega⟩
  by_cases two : r=2
  · exact ⟨n,1,0,by omega,by omega⟩
  have next : k+(r+n)=triangle (n+1) := by rw [triangle_succ]; omega
  exact ⟨n+1,place (by omega) (by omega) next⟩

/-- Encoded order and number of three-cliques for each attainable k below 562. -/
private def witnesses : Array Nat := #[
  0,32,0,48,65,80,64,0,81,0,80,98,0,97,113,96,112,114,128,113,0,112,0,128,130,0,129,0,
  128,145,147,144,146,0,145,160,144,0,161,163,160,162,0,161,0,160,178,0,177,179,176,178,0,177,193,176,
  192,194,196,193,195,192,194,208,193,0,192,211,208,210,212,209,211,208,210,0,209,226,208,225,227,224,226,228,
  225,227,224,226,241,225,240,224,0,241,243,240,242,244,241,243,240,242,0,241,0,240,258,260,257,259,256,258,
  260,257,259,256,258,0,257,273,256,272,274,276,273,275,272,274,276,273,275,272,274,288,273,0,272,291,288,290,
  292,289,291,288,290,292,289,291,288,290,0,289,306,288,305,307,304,306,308,305,307,304,306,308,305,307,304,306,
  321,305,320,304,324,321,323,320,322,324,321,323,320,322,324,321,323,320,322,0,321,339,320,338,340,337,339,336,
  338,340,337,339,336,338,340,337,339,336,338,354,337,353,336,352,354,356,353,355,352,354,356,353,355,352,354,356,
  353,355,352,354,368,353,0,352,371,368,370,372,369,371,368,370,372,369,371,368,370,372,369,371,368,370,0,369,
  386,368,385,387,384,386,388,385,387,384,386,388,385,387,384,386,388,385,387,384,386,401,385,400,384,404,401,403,
  400,402,404,401,403,400,402,404,401,403,400,402,404,401,403,400,402,0,401,419,400,418,420,417,419,416,418,420,
  417,419,416,418,420,417,419,416,418,420,417,419,416,418,434,417,433,416,432,434,436,433,435,432,434,436,433,435,
  432,434,436,433,435,432,434,436,433,435,432,434,448,433,452,432,451,448,450,452,449,451,448,450,452,449,451,448,
  450,452,449,451,448,450,452,449,451,448,450,467,449,466,448,465,467,464,466,468,465,467,464,466,468,465,467,464,
  466,468,465,467,464,466,468,465,467,464,466,481,465,480,464,484,481,483,480,482,484,481,483,480,482,484,481,483,
  480,482,484,481,483,480,482,484,481,483,480,482,0,481,499,480,498,500,497,499,496,498,500,497,499,496,498,500,
  497,499,496,498,500,497,499,496,498,500,497,499,496,498,514,497,513,496,512,514,516,513,515,512,514,516,513,515,
  512,514,516,513,515,512,514,516,513,515,512,514,516,513,515,512,514,528,513,532,512,531,528,530,532,529,531,528,
  530,532,529,531,528,530,532,529,531,528,530,532,529,531,528,530,532,529,531,528,530,547,529,546,528,545,547,544,
  546,548,545,547,544,546,548,545,547,544,546,548,545,547,544,546,548,545,547,544,546,548,545,547,544,546,561,545,
  560,544]

private def fourCount (n k a : Nat) : Nat := (triangle n-(k+2*a))/5
private def good (n k a : Nat) : Bool :=
  let b := fourCount n k a
  decide (3*a+4*b≤n ∧ k+2*a+5*b=triangle n)

private def actual (k : Nat) : Bool :=
  let w := witnesses[k]!
  good (w/16) k (w%16)

private def missing (k : Nat) : Bool :=
  (List.range 40).all (fun n => (List.range 14).all (fun a => !good n k a))

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem certified : (List.range 562).all (fun k => gaps.contains k || actual k) = true := by
  decide +kernel

private theorem excluded : gaps.all missing = true := by decide +kernel

private theorem bounded : gaps.all (fun k => decide (k≤432)) = true := by decide +kernel

private theorem not_gap {n k : Nat} (data : Layout n k) : k∉gaps := by
  intro hk
  have small : k≤432 := of_decide_eq_true (List.all_eq_true.mp bounded k hk)
  obtain ⟨a,b,cap,total⟩ := data
  have ord : n<40 := by
    by_cases o : n<40
    · exact o
    · have prod := Nat.mul_le_mul_left n (show 38≤n-1 by omega)
      rw [Nat.mul_comm n 38] at prod
      unfold triangle at total
      omega
  have bound : a<14 := by omega
  have off := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp excluded k hk) n (List.mem_range.mpr ord)) a (List.mem_range.mpr bound)
  have fixed : fourCount n k a=b := by unfold fourCount; omega
  have on : good n k a=true := by simp [good,fixed,cap,total]
  simp [on] at off

/-- The monochrome 3/4-block palette has exactly 27 unattainable internal counts. -/
theorem classification (k : Nat) : (∃ n, Layout n k) ↔ k∉gaps := by
  constructor
  · rintro ⟨n,hn⟩
    exact not_gap hn
  · intro hk
    by_cases big : 562≤k
    · exact tail big
    · have check := List.all_eq_true.mp certified k (List.mem_range.mpr (show k<562 by omega))
      have ok : actual k=true := by simpa [hk] using check
      let w := witnesses[k]!
      have sound : 3*(w%16)+4*fourCount (w/16) k (w%16)≤w/16 ∧
          k+2*(w%16)+5*fourCount (w/16) k (w%16)=triangle (w/16) :=
        of_decide_eq_true ok
      exact ⟨w/16,w%16,fourCount (w/16) k (w%16),sound⟩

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

theorem counts : gaps.length=27 ∧ targets.length=54 := by decide
theorem sharp : ¬∃ n, Layout n 432 := fun h => (classification _).mp h (by decide +kernel)
theorem from_433 {k : Nat} (hk : 433≤k) : ∃ n, Layout n k := by
  apply (classification k).mpr
  intro h
  have bound := of_decide_eq_true (List.all_eq_true.mp bounded k h)
  omega

#print axioms classification
end EricksonFamily.MonoThreeFour
