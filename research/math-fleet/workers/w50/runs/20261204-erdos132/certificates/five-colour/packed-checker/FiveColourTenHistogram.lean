prelude
import Init.Data.List.Count
import Init.Data.List.Range
import Init.Data.List.Lemmas
import Init.ByCases
import Init.NotationExtra

namespace Erdos132.FiveColourTenHistogram

def listed : List (List Nat) :=
  [[0,0,1,1,2,2,3,3,0,4,1,3,3,1,2,3,0,3,1,1,3,3,2,0,2,3,0,3,4,2,0,3,4,3,2,2,0,1,1,1,0,1,1,1,1],
   [0,0,1,2,2,2,2,3,3,2,3,3,2,2,0,2,1,3,2,3,0,2,1,2,4,4,2,2,3,3,3,3,1,4,3,1,3,3,4,0,3,2,2,3,4],
   [0,0,1,2,3,1,3,2,4,0,2,3,1,3,2,1,4,3,1,2,2,1,3,4,4,4,1,3,3,3,4,3,1,3,3,3,3,1,3,4,4,3,4,3,3],
   [0,0,1,2,3,2,3,1,0,4,1,3,1,2,2,3,0,2,2,2,3,1,1,0,2,0,4,2,0,3,1,1,0,3,1,0,3,0,1,1,0,1,1,1,1],
   [0,1,0,2,3,3,0,2,4,3,0,1,0,4,4,3,2,2,0,0,2,3,3,4,3,4,2,3,4,3,3,4,4,2,3,3,2,4,3,4,3,3,3,3,3],
   [0,1,1,2,2,3,4,4,3,0,0,0,0,0,0,0,0,1,3,4,4,3,2,2,4,3,2,2,3,4,4,1,2,1,3,3,1,2,1,4,1,2,3,1,4],
   [0,1,1,2,2,3,4,4,3,2,2,1,1,4,3,3,4,4,0,3,2,4,1,3,3,0,3,1,4,2,4,1,3,2,4,4,2,3,1,2,0,1,1,0,2],
   [0,1,2,0,3,2,4,3,4,2,1,3,0,4,2,4,3,4,2,3,0,2,3,0,3,2,2,0,0,3,4,2,0,0,3,0,2,3,0,1,4,0,0,4,0],
   [0,1,2,1,3,4,4,2,0,2,1,3,1,4,2,4,0,0,2,4,0,2,4,4,4,2,0,4,2,4,4,1,2,0,4,1,0,2,4,4,4,2,4,4,4],
   [0,1,2,2,1,3,3,1,4,2,1,1,2,3,3,4,1,4,2,3,4,1,1,3,3,2,4,1,3,1,4,1,4,3,1,1,4,1,3,3,1,1,1,1,1],
   [0,1,2,3,0,0,3,1,4,3,4,0,0,1,1,4,3,0,4,0,4,1,1,3,3,1,1,3,4,1,1,4,3,1,1,3,4,3,1,1,3,1,1,1,1],
   [0,1,2,3,0,0,4,2,1,2,3,0,0,2,1,1,3,2,0,4,3,0,3,1,1,0,1,0,2,3,2,1,3,2,2,3,2,3,2,2,3,2,1,2,2],
   [0,1,2,3,0,4,3,1,4,4,2,0,3,3,4,2,1,3,3,2,0,2,4,1,1,1,4,4,0,3,4,0,1,2,2,1,0,4,3,2,1,2,3,0,0],
   [0,1,2,3,1,4,1,0,4,1,0,4,3,1,4,0,3,4,0,1,3,3,3,0,1,3,1,3,0,3,1,3,4,3,0,2,0,4,3,0,3,4,3,3,3],
   [0,1,2,3,1,4,1,2,0,4,1,1,3,2,2,4,0,1,0,1,0,4,4,2,2,4,4,0,2,4,4,0,4,2,4,2,2,0,4,2,4,4,4,4,4],
   [0,1,2,3,1,4,2,4,3,2,1,3,4,1,4,2,3,4,1,1,3,3,2,4,1,0,4,2,3,4,4,2,4,4,3,1,4,3,2,3,4,4,4,4,4],
   [0,1,2,3,2,4,4,1,3,2,1,2,3,4,4,3,1,3,2,0,3,2,1,4,0,2,3,2,4,1,1,1,3,4,3,1,3,3,4,4,3,3,3,3,3],
   [0,1,2,3,4,2,2,3,0,2,1,2,2,4,3,1,0,4,1,2,0,2,0,3,2,0,2,1,1,3,3,1,0,3,1,1,1,3,1,3,0,1,1,1,1],
   [0,1,2,3,4,2,3,4,1,1,3,2,2,4,4,3,1,2,2,3,3,4,4,1,4,1,4,1,3,4,4,1,3,1,4,3,1,4,4,4,1,4,4,4,4]]

def counts (word : List Nat) : List Nat :=
  (List.range 5).map fun colour => word.count colour

private def insertCount (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insertCount x ys

def sortedCounts (word : List Nat) : List Nat :=
  (counts word).foldr insertCount []

def capped (word : List Nat) : Prop := (counts word).all (fun m => decide (m ≤ 13)) = true

def capClass (word : List Nat) : Prop :=
  sortedCounts word = [3,8,9,12,13] ∨ sortedCounts word = [5,10,10,10,10] ∨
    sortedCounts word = [9,9,9,9,9]

def valid (word : List Nat) : Bool :=
  let s := sortedCounts word
  word.length == 45 && (counts word).all (fun m => decide (0 < m)) &&
    decide (3 ≤ ((counts word).filter fun m => decide (m ≤ 10)).length) &&
    (!(counts word).all (fun m => decide (m ≤ 13)) ||
      (s == [3,8,9,12,13] || s == [5,10,10,10,10] || s == [9,9,9,9,9]))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked : listed.all valid = true := by decide +kernel

theorem histogram_of_cap {word : List Nat} (hw : word ∈ listed) (hc : capped word) :
    capClass word := by
  have h := List.all_eq_true.mp checked word hw
  have hh : (counts word).all (fun m => decide (m ≤ 13)) = true := hc
  simpa [valid,capClass,hh,or_assoc] using (Bool.and_eq_true_iff.mp h).2

theorem at_least_three {word : List Nat} (hw : word ∈ listed) :
    3 ≤ ((counts word).filter fun m => decide (m ≤ 10)).length := by
  have h := List.all_eq_true.mp checked word hw
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

end Erdos132.FiveColourTenHistogram
#print axioms Erdos132.FiveColourTenHistogram.checked
#print axioms Erdos132.FiveColourTenHistogram.histogram_of_cap
#print axioms Erdos132.FiveColourTenHistogram.at_least_three
