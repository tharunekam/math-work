module
prelude
public import FiniteWindowBridge
public import IndexedBH
public import TargetGapLargeCollision

@[expose] public section
namespace Erdos41.ThreeHalvesFourthTail
open ThreeHalvesZero RationalPowerOrder TargetGapCertificate

def window : List Nat := (List.range 27).map (fun i=>floorValue (i+21))

private theorem window_mem (i : Nat) (lo : 21≤i) (hi : i<48) : floorValue i∈window := by
  apply List.mem_map.mpr
  refine ⟨i-21,List.mem_range.mpr (by omega),?_⟩
  rw [show i-21+21=i by omega]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem window_inj (i j : Nat) (lo : 21≤i ∧ i<48) (hi : 21≤j ∧ j<48)
    (eq : floorValue i=floorValue j) : i=j := by
  have check : ∀x y : Fin 48,21≤x.val → 21≤y.val →
      floorValue x.val=floorValue y.val → x.val=y.val := by decide +kernel
  exact check ⟨i,lo.2⟩ ⟨j,hi.2⟩ lo.1 hi.1 eq

/-- The large signed-gap certificate and the 27,405 checked finite
window quadruples suffice for all exponents and for repetitions. -/
theorem upper (large : Certified ⟨4*2^48,3^48,some 4⟩ ⟨7,0,1,1,0,true⟩)
    (finite : BH 4 (fun x=>x∈window)) (m : Nat) (late : 21≤m) :
    BH 4 (tail floorValue m) := by
  apply IndexedBH.of_disjoint 4 (fun i=>m≤i) floorValue
  intro xs ys ne size bal px py dis same
  have both : xs++ys≠[] := by simp [ne]
  let F:=(xs++ys).max both
  have peak : F∈xs++ys := List.max_mem both
  have xbound (e : Nat) (he : e∈xs) : e≤F := List.le_max_of_mem (List.mem_append_left _ he)
  have ybound (e : Nat) (he : e∈ys) : e≤F := List.le_max_of_mem (List.mem_append_right _ he)
  by_cases before : F<48
  · exact FiniteWindowBridge.excludes 4 floorValue (fun x=>x∈window) (fun i=>21≤i ∧ i<48)
      finite (fun i hi=>window_mem i hi.1 hi.2) window_inj xs ys ne size bal
      (fun i hi=>⟨Nat.le_trans late (px i hi),Nat.lt_of_le_of_lt (xbound i hi) before⟩)
      (fun i hi=>⟨Nat.le_trans late (py i hi),Nat.lt_of_le_of_lt (ybound i hi) before⟩) dis same
  · have xwing (i : Nat) (hi : i∈xs) : 14≤i ∧ i≤F := ⟨by have := px i hi; omega,xbound i hi⟩
    have ywing (i : Nat) (hi : i∈ys) : 14≤i ∧ i≤F := ⟨by have := py i hi; omega,ybound i hi⟩
    rcases List.mem_append.mp peak with left|right
    · exact TargetGapLargeCollision.excludes large F xs ys (by omega) left xwing ywing dis size bal same
    · exact TargetGapLargeCollision.excludes large F ys xs (by omega) right ywing xwing
        (fun z hz hx=>dis z hx hz) (bal ▸ size) bal.symm same.symm

/-- The two explicit four-term representations at exponent 20 persist
for every earlier starting point. -/
theorem lower (m : Nat) (early : m≤20) : ¬BH 4 (tail floorValue m) := by
  let l : List Nat:=[20,23,25,34]
  let r : List Nat:=[26,26,31,33]
  have lg (i : Nat) (hi : i∈l) : m≤i := by
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  have rg (i : Nat) (hi : i∈r) : m≤i := by
    simp only [r,List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  have supp (u : List Nat) (above : ∀i∈u,m≤i) : ∀z∈u.map floorValue,tail floorValue m z := by
    intro z hz
    obtain ⟨i,hi,eq⟩:=List.mem_map.mp hz
    exact ⟨i,above i hi,eq⟩
  intro h
  have perm:=h (l.map floorValue) (r.map floorValue) (supp l lg) (supp r rg) rfl rfl
    (by decide +kernel)
  have absent : 3325∉r.map floorValue := by decide +kernel
  exact absent (perm.mem_iff.mp (by decide +kernel))

theorem classification (large : Certified ⟨4*2^48,3^48,some 4⟩ ⟨7,0,1,1,0,true⟩)
    (finite : BH 4 (fun x=>x∈window)) (m : Nat) :
    BH 4 (tail floorValue m) ↔ 21≤m := by
  refine ⟨?_,upper large finite m⟩
  intro h
  by_cases late : 21≤m
  · exact late
  · exact False.elim (lower m (by omega) h)

end Erdos41.ThreeHalvesFourthTail
#print axioms Erdos41.ThreeHalvesFourthTail.upper
#print axioms Erdos41.ThreeHalvesFourthTail.lower
#print axioms Erdos41.ThreeHalvesFourthTail.classification
