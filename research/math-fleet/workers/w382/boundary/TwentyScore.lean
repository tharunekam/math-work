import MaskCapacity20Complete
import ImplicitMatrix

namespace Erdos142Interval90.TwentyScore
open FourTermInterval FourTermInterval.GroupedMask FourTermInterval.AvailabilityCatalogue

def pieces (rightFirst : Bool) (n : Nat) : List Nat :=
  if n ≤ 20 then [n] else if n ≤ 40 then
    if rightFirst then [n-20,20] else [20,n-20]
  else if rightFirst then [n-40,20,20] else [20,20,n-40]

theorem size (order : Bool) (n : Nat) (_ : n ≤ 45) : (pieces order n).sum = n := by
  cases order <;> unfold pieces <;> split <;> (try split) <;> simp <;> omega

theorem small (order : Bool) (n : Nat) (room : n ≤ 45) (k : Nat)
    (member : k ∈ pieces order n) : k ≤ 20 := by
  cases order <;> unfold pieces at member <;> split at member <;>
    (try split at member) <;> simp at member <;> omega

def charge (order : Bool) (start n banned : Nat) :=
  cost MaskCapacity.Table20.cap (available 45 banned) start (pieces order n)

theorem charge_valid (order : Bool) : ValidScore 45 (charge order) :=
  masked_valid (width := 45) (tile := 20)
    (fun word inside => MaskCapacity.Table20.upper word inside) (pieces order) (size order) (small order)

def weight (start n banned : Nat) := min (charge false start n banned) (charge true start n banned)

theorem valid : ValidScore 45 weight := min_valid (charge_valid false) (charge_valid true)

end Erdos142Interval90.TwentyScore

namespace Erdos142Interval90.CrossingMatrix

theorem Encoding.verify_append (e : Encoding) (left right : List Nat) (i : Nat) :
    e.verify i (left ++ right) = (e.verify i left && e.verify (i+left.length) right) := by
  induction left generalizing i with
  | nil => rfl
  | cons w ws ih =>
    have shift : i + (w :: ws).length = (i + 1) + ws.length := by
      simp only [List.length_cons]
      omega
    rw [shift]
    change (e.atIndex i w && e.verify (i+1) (ws ++ right)) =
      ((e.atIndex i w && e.verify (i+1) ws) && e.verify ((i+1)+ws.length) right)
    rw [ih, Bool.and_assoc]

theorem Encoding.verify_join (e : Encoding) {left right : List Nat} {i j : Nat}
    (first : e.verify i left = true) (length : i + left.length = j)
    (second : e.verify j right = true) : e.verify i (left ++ right) = true := by
  simp only [Encoding.verify_append,first,length,second,Bool.true_and]

end Erdos142Interval90.CrossingMatrix
