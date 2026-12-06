import Lean
open Lean Grind

namespace MO515077.PrimitiveRowGeometry

/-- One unit of slack, with parity, fixes the integral matrix length. -/
theorem row_parity (L bot top : Nat) (hbot : bot≤L) (htop : top≤L+1)
    (gate : L≤top ∨ L≤bot+1) :
    L = max bot (top-1) + (L%2+2-(max bot (top-1))%2)%2 := by
  omega

/-- The weighted count of the three mutually disjoint physical cusp tubes. -/
theorem three_tubes (a b s u na nb nc total : Nat)
    (right_a : 7*a+4*u ≤ 4*na+7*s) (right_b : 7*b ≤ 4*nb)
    (rotate_a : a+s ≤ nb) (exit_b : b ≤ nc)
    (physical : na+nb+nc ≤ total) :
    93*(a+b)+44*u ≤ 44*total+61*s := by
  have w := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 11 right_a) (Nat.mul_le_mul_left 7 right_b))
    (Nat.add_le_add (Nat.mul_le_mul_left 16 rotate_a) (Nat.mul_le_mul_left 44 exit_b))
  have p := Nat.mul_le_mul_left 44 physical
  omega

theorem terminal_nonrise (m prev s u : Nat)
    (cases_s : s=0 ∨ s=2 ∨ s=4) (four : s=4 → 2≤u)
    (mass : 25≤m) (h : 93*m+44*u ≤ 44*(prev+m)+61*s) : m≤prev := by
  rcases cases_s with z | z | z <;> omega

/-- Reconstruct the second row from its phase even when neither generator
of the primitive first row is a unit modulo the level. -/
theorem primitive_phase (a b c d x y n j k : Int)
    (one : a*d-b*c=1+n*j) (two : a*y-b*x=1+n*k) :
    c+(d*x-c*y)*a-x=n*(j*x-k*c) ∧ d+(d*x-c*y)*b-y=n*(j*y-k*d) := by
  constructor
  · calc
      _ = (a*d-b*c-1)*x-(a*y-b*x-1)*c := by grind
      _ = _ := by rw [one,two]; grind
  · calc
      _ = (a*d-b*c-1)*y-(a*y-b*x-1)*d := by grind
      _ = _ := by rw [one,two]; grind

/-- Consecutive births control signed-rank increases after ordinary cyclic dilation. -/
theorem interval_rank_bounds (old nextValue eold edilation enew births newBirths losses : Int)
    (old_count : old=eold+births) (next_count : nextValue=enew+newBirths)
    (gaps : edilation=eold-losses) (effect_lower : -births≤enew-edilation)
    (effect_upper : enew-edilation≤2*births) :
    newBirths-2*births-losses ≤ nextValue-old ∧ nextValue-old ≤ newBirths+births-losses := by
  omega


/-- The first difference of physical sphere sizes, with the multiplicity-two
targets removed exactly once. All counts use the same radius and physical phases. -/
theorem interval_rank_exact (old newRank oldFront dilatedFront newFront
    births newBirths gapLoss covered ends doubleHits : Int)
    (countOld : old=oldFront+births) (countNew : newRank=newFront+newBirths)
    (gap : dilatedFront=oldFront-gapLoss)
    (incidence : newFront+covered+doubleHits=dilatedFront+ends) :
    newRank-old=newBirths-births-gapLoss-covered+ends-doubleHits := by
  omega

/-- Orientations into a fresh one-point gap have multiplicity at most two.
This eliminates the double-hit count from sufficient one-sided tests. -/
theorem interval_incidence_bounds (change base ends doubleHits : Int)
    (identity : change = base+ends-doubleHits)
    (nonnegative : 0≤doubleHits) (degree : 2*doubleHits≤ends) :
    base+(ends+1)/2 ≤ change ∧ change ≤ base+ends := by
  omega

#print axioms interval_rank_exact
#print axioms interval_incidence_bounds
#print axioms row_parity
#print axioms three_tubes
#print axioms terminal_nonrise
#print axioms primitive_phase
#print axioms interval_rank_bounds

end MO515077.PrimitiveRowGeometry
