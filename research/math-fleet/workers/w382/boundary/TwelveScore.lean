import MaskCapacity12Complete
import AvailabilityCatalogue

namespace Erdos142Interval90.TwelveScore
open FourTermInterval FourTermInterval.GroupedMask FourTermInterval.AvailabilityCatalogue

def parts (n : Nat) : List Nat :=
  if n ≤ 12 then [n] else if n ≤ 24 then [12,n-12] else if n ≤ 36 then [12,12,n-24] else [12,12,12,n-36]

theorem size (n : Nat) (_ : n ≤ 45) : (parts n).sum = n := by
  unfold parts
  split <;> (try split) <;> (try split) <;> simp <;> omega

theorem small (n : Nat) (room : n ≤ 45) (k : Nat) (member : k ∈ parts n) : k ≤ 12 := by
  unfold parts at member
  split at member <;> (try split at member) <;> (try split at member) <;> simp at member <;> omega

def weight (start n banned : Nat) :=
  cost MaskCapacity.Table12.cap (available 45 banned) start (parts n)

theorem valid : ValidScore 45 weight :=
  masked_valid (width := 45) (tile := 12)
    (fun word inside => MaskCapacity.Table12.upper word inside) parts size small

end Erdos142Interval90.TwelveScore
