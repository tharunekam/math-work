import SmallRingWitnessData
import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace Erdos132.SmallRingCatalogue

open Erdos132.SmallRingWitnessData

abbrev Key := ℕ × ℕ × ℕ

def familyKey (s : Stratum) : Key := (s.n,s.m,s.phase)
def witnessKey (w : Witness) : Key := (w.fixedOrder,w.internalIndex,w.crossIndex)

def orientations (n m : ℕ) : List ℕ := if n=m then [n] else [n,m]

def casesFor (n m p : ℕ) : List Key :=
  (orientations n m).flatMap fun fixed =>
    (List.range (fixed/2)).flatMap fun i =>
      (List.range ((n+2-p)/2)).map fun j => (fixed,i,j)

def allowed (n m : ℕ) : Prop :=
  3 ≤ n ∧ n ≤ 25 ∧ 0 < m ∧ m ≤ n ∧ m ∣ n ∧ 5 ≤ n+m ∧ (n=m ∨ n ≤ 9)

instance (n m : ℕ) : Decidable (allowed n m) := by unfold allowed; infer_instance

def families : List Key :=
  (List.range 26).flatMap fun n =>
    ((List.range (n+1)).filter fun m => decide (allowed n m)).flatMap fun m =>
      [0,1].map fun p => (n,m,p)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- All 70 order/phase strata occur exactly in the stated finite reduction. -/
theorem family_inventory : strata.toList.map familyKey = families := by decide

/-- For every orientation every internal chord and every folded cross sector
occurs as a first collision in the exact table. -/
theorem collision_inventory : strata.toList.all (fun s =>
    decide (s.cases.toList.map witnessKey = casesFor s.n s.m s.phase)) = true := by decide

theorem find_family {n m p : ℕ} (size : allowed n m) (phase : p ≤ 1) :
    ∃ s ∈ strata.toList, s.n=n ∧ s.m=m ∧ s.phase=p := by
  have hn := size.2.1
  have hm := size.2.2.2.1
  have mem : (n,m,p) ∈ families := by
    apply List.mem_flatMap.mpr
    refine ⟨n,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨m,?_,?_⟩⟩
    · simp [List.mem_filter,List.mem_range,size,show m<n+1 by omega]
    · apply List.mem_map.mpr
      refine ⟨p,?_,rfl⟩
      have two : p=0 ∨ p=1 := by omega
      simpa using two
  rw [←family_inventory] at mem
  obtain ⟨s,hs,hk⟩ := List.mem_map.mp mem
  have eq : s.n=n ∧ s.m=m ∧ s.phase=p := by simpa [familyKey] using hk
  exact ⟨s,hs,eq⟩

theorem find_collision (s : Stratum) (hs : s ∈ strata.toList)
    (fixed i j : ℕ) (orientation : fixed=s.n ∨ fixed=s.m)
    (internal : i < fixed/2) (cross : j < (s.n+2-s.phase)/2) :
    ∃ w ∈ s.cases.toList, w.fixedOrder=fixed ∧ w.internalIndex=i ∧ w.crossIndex=j := by
  have ho : fixed ∈ orientations s.n s.m := by
    by_cases e : s.n=s.m <;> rcases orientation with f|f <;> simp [orientations,e,f]
  have h : (fixed,i,j) ∈ casesFor s.n s.m s.phase :=
    List.mem_flatMap.mpr ⟨fixed,ho,List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr internal,List.mem_map.mpr ⟨j,List.mem_range.mpr cross,rfl⟩⟩⟩
  have exactCases := of_decide_eq_true (List.all_eq_true.mp collision_inventory s hs)
  rw [←exactCases] at h
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
  exact ⟨w,hw,by simpa [witnessKey] using eq⟩

end Erdos132.SmallRingCatalogue
#print axioms Erdos132.SmallRingCatalogue.family_inventory
#print axioms Erdos132.SmallRingCatalogue.collision_inventory
#print axioms Erdos132.SmallRingCatalogue.find_family
#print axioms Erdos132.SmallRingCatalogue.find_collision
