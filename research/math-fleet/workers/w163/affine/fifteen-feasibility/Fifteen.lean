import Lean

namespace W163.Fifteen

set_option maxHeartbeats 2000000

-- Occupancy order: singleton, triple, u-pair, v-pair, diagonal, full.
theorem classify33 (a b p q d f : Nat)
    (hu : a + b + 2 * (q+d) = 3)
    (hv : a + b + 2 * (p+d) = 3)
    (ho : a + 3*b + 2*(p+q+d) + 4*f = 15) :
    (a=0 ∧ b=1 ∧ p=1 ∧ q=1 ∧ d=0 ∧ f=2) ∨
    (a=1 ∧ b=0 ∧ p=0 ∧ q=0 ∧ d=1 ∧ f=3) ∨
    (a=1 ∧ b=2 ∧ p=0 ∧ q=0 ∧ d=0 ∧ f=2) ∨
    (a=3 ∧ b=0 ∧ p=0 ∧ q=0 ∧ d=0 ∧ f=3) := by
  have hpq : p = q := by omega
  have hab : a + b = 1 ∨ a + b = 3 := by omega
  rcases hab with h | h
  · have hqd : q + d = 1 := by omega
    have hq : q = 0 ∨ q = 1 := by omega
    rcases hq with h0 | h1 <;> omega
  · omega

theorem classify13 (a b p q d f : Nat)
    (hu : a + b + 2 * (q+d) = 1)
    (hv : a + b + 2 * (p+d) = 3)
    (ho : a + 3*b + 2*(p+q+d) + 4*f = 15) :
    a=1 ∧ b=0 ∧ p=1 ∧ q=0 ∧ d=0 ∧ f=3 := by
  omega

theorem classify11 (a b p q d f : Nat)
    (hu : a + b + 2 * (q+d) = 1)
    (hv : a + b + 2 * (p+d) = 1)
    (ho : a + 3*b + 2*(p+q+d) + 4*f = 15) :
    a=0 ∧ b=1 ∧ p=0 ∧ q=0 ∧ d=0 ∧ f=3 := by
  omega

-- Choose six of the seven matching edges in three full and one triple square.
theorem sixOfSeven (x y z t : Nat)
    (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2) (ht : t ≤ 1)
    (hs : x+y+z+t=6) :
    (x=2 ∧ y=2 ∧ z=2 ∧ t=0) ∨
    (x=1 ∧ y=2 ∧ z=2 ∧ t=1) ∨
    (x=2 ∧ y=1 ∧ z=2 ∧ t=1) ∨
    (x=2 ∧ y=2 ∧ z=1 ∧ t=1) := by
  omega

theorem xorThree (b : Bool) : (b ^^ b) ^^ b = b := by
  cases b <;> decide

#print axioms classify33
#print axioms classify13
#print axioms classify11
#print axioms sixOfSeven
#print axioms xorThree

end W163.Fifteen
