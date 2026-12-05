import UniquePacking
import CatalogueCNF

namespace Erdos142Interval90.BicliqueAnchors

open FourTermInterval FourTermInterval.Extrema CatalogueCNF

/-- Keep the whole odd side and the selected even anchor points. -/
def restrictEven (s : Nat → Bool) (anchor i : Nat) : Bool :=
  if i % 2 = 0 then s i && anchor.testBit (i/2) else s i

private theorem retained {s : Nat → Bool} {anchor i : Nat} (h : restrictEven s anchor i = true) :
    s i = true := by
  unfold restrictEven at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · exact h

theorem restrict_free {s : Nat → Bool} {n : Nat} (free : Free s n) (anchor : Nat) :
    Free (restrictEven s anchor) n := by
  intro a d positive last x y z w
  exact free a d positive last (retained x) (retained y) (retained z) (retained w)

theorem odd_stays (s : Nat → Bool) (anchor j : Nat) :
    restrictEven s anchor (2*j+1) = s (2*j+1) := by
  simp only [restrictEven, show (2*j+1)%2 ≠ 0 by omega, if_false]

theorem even_is_anchor {s : Nat → Bool} {n anchor j : Nat}
    (contains : Contains (fun i => s (2*i)) n anchor) (small : j<n) :
    restrictEven s anchor (2*j) = anchor.testBit j := by
  simp only [restrictEven, show (2*j)%2 = 0 by omega, if_true, show (2*j)/2 = j by omega]
  cases bit : anchor.testBit j with
  | false => simp
  | true => simp [contains j small bit]

/-- A bound proved with exactly these even positions also governs every even superset. -/
theorem odd_bound_of_anchor {n anchor b : Nat}
    (normal : mask anchor.testBit 0 n = anchor)
    (fixed : ∀ t : Nat → Bool, Free t (2*n) → mask (fun j => t (2*j)) 0 n = anchor →
      count (fun j => t (2*j+1)) 0 n ≤ b)
    {s : Nat → Bool} (free : Free s (2*n)) (contains : Contains (fun j => s (2*j)) n anchor) :
    count (fun j => s (2*j+1)) 0 n ≤ b := by
  let t := restrictEven s anchor
  have evenMask : mask (fun j => t (2*j)) 0 n = anchor := by
    exact (UniquePacking.same_totals 0 n (fun j _ h => even_is_anchor contains (by omega : j<n))).2.trans normal
  have sameOdd : (fun j => t (2*j+1)) = (fun j => s (2*j+1)) := funext (odd_stays s anchor)
  exact sameOdd ▸ fixed t (restrict_free free anchor) evenMask

/-- One covered anchor suffices even when several anchors extend to the same full word. -/
theorem total_of_covered {n e b : Nat} {s : Nat → Bool} (free : Free s (2*n))
    (evenCount : count (fun j => s (2*j)) 0 n ≤ e) (anchors : List Nat)
    (covered : ∃ a ∈ anchors, Contains (fun j => s (2*j)) n a)
    (normal : ∀ a ∈ anchors, mask a.testBit 0 n = a)
    (fixed : ∀ a ∈ anchors, ∀ t : Nat → Bool, Free t (2*n) → mask (fun j => t (2*j)) 0 n = a →
      count (fun j => t (2*j+1)) 0 n ≤ b) : count s 0 (2*n) ≤ e+b := by
  obtain ⟨a,mem,h⟩ := covered
  have odd := odd_bound_of_anchor (normal a mem) (fixed a mem) free h
  have total := count_split s 0 n
  change count s 0 (2*n) = count (fun j => s (2*j)) 0 n + count (fun j => s (2*j+1)) 0 n at total
  rw [total]
  exact Nat.add_le_add evenCount odd

#print axioms odd_bound_of_anchor
#print axioms total_of_covered

end Erdos142Interval90.BicliqueAnchors
