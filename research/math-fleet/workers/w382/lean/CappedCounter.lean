import BalancedCounter
import AffineCover
import Quarter22And23

namespace Erdos142Interval90.BalancedCounter
open FourTermInterval FourTermInterval.AffineCover

/-- Cardinality bounds used when an internal counter covers an arithmetic progression. -/
def capBank : List (Nat × Nat) := [(5,4),(6,5),(11,8),(12,8),(22,13),(23,14)]

theorem capBank_sound : BankSound capBank := by
  intro width cap member s free
  simp only [capBank,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact upper_of_search (by decide +kernel) free
  · exact upper_of_search (by decide +kernel) free
  · exact upper_of_search (by decide +kernel) free
  · exact upper12 free
  · exact Erdos142Interval90.UniversalQuarters.upper22 free
  · exact Erdos142Interval90.UniversalQuarters.upper23 free

def clipped (s : Nat → Bool) (xs : List Nat) (limit t : Nat) : Bool :=
  decide (t ≤ limit) && threshold s xs t

theorem clipped_eq {s : Nat → Bool} {xs : List Nat} {cap target t : Nat}
    (bounded : population s xs ≤ cap) (used : t ≤ target) :
    clipped s xs (min target cap) t = threshold s xs t := by
  by_cases h : t ≤ cap
  · simp [clipped, Nat.le_min, used, h]
  · have empty : ¬ t ≤ population s xs := by omega
    simp [clipped, threshold, empty]

theorem clipped_window {n : Nat} {s : Nat → Bool} (free : Free s n) (r : Window)
    (valid : admissible n capBank r = true) {target t : Nat} (used : t ≤ target) :
    clipped s (points r) (min target r.cap) t = threshold s (points r) t :=
  clipped_eq (window_bound capBank_sound free r valid) used

/-- Even if the final stored threshold of either child is omitted, the split
clause is true under the valuation induced by the original subset. -/
theorem clipped_split {s : Nat → Bool} {left right : List Nat} {lcap rcap target : Nat}
    (leftBound : population s left ≤ lcap) (rightBound : population s right ≤ rcap)
    (a b : Nat) (used : a+b+1 ≤ target) :
    (!threshold s (left++right) (a+b+1) || clipped s left (min target lcap) (a+1) ||
      clipped s right (min target rcap) (b+1)) = true := by
  rw [clipped_eq leftBound (by omega), clipped_eq rightBound (by omega)]
  exact split_clause s left right a b

#print axioms capBank_sound
#print axioms clipped_window
#print axioms clipped_split
end Erdos142Interval90.BalancedCounter
