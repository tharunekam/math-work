import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos132.CircleRigidTriples

/-- Up to six starts per cyclic ordering can use an observer as a core
site. Markov's inequality removes at most half of all starts. -/
theorem eligible (m W K short long good : ℕ) (many : 24≤m) (wp : 0<W)
    (total : short+long=m*K) (cost : 16*W*long≤8*W*(m*K))
    (overlaps : short≤good+6*K) : m*K≤4*good := by
  have half : 2*long≤m*K := by
    apply Nat.le_of_mul_le_mul_left (c:=8*W) _ (by positivity)
    calc
      8*W*(2*long)=16*W*long := by ring
      _≤_ := cost
  have sites := Nat.mul_le_mul_right K many
  omega

/-- The power estimate once the short signed-rank labels have been counted.
F is the number of admissible normalized planar realizations per code. -/
theorem orbit_power (m W K good F : ℕ) (enough : m≤2*W)
    (starts : m*K≤4*good)
    (codes : good≤F*W^2*(2*(16*W/m)+1)^4) :
    m^5*K≤(4*F*34^4)*W^6 := by
  let h := 2*(16*W/m)+1
  have floor := Nat.div_mul_le_self (16*W) m
  have size : m*h≤34*W := by
    calc
      m*h=2*((16*W/m)*m)+m := by dsimp [h];ring
      _≤34*W := by omega
  calc
    m^5*K=(m*K)*m^4 := by ring
    _≤(4*good)*m^4 := Nat.mul_le_mul_right _ starts
    _≤(4*(F*W^2*h^4))*m^4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ codes)
    _=4*F*W^2*(m*h)^4 := by ring
    _≤4*F*W^2*(34*W)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 4)
    _=_ := by ring

end Erdos132.CircleRigidTriples
#print axioms Erdos132.CircleRigidTriples.eligible
#print axioms Erdos132.CircleRigidTriples.orbit_power
