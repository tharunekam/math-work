module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Omega
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.SixthRationalDirection

def radial (m n : Nat) : Nat :=
  262144*(m^0*n^6) +
    65536*(m^1*n^5) +
    24576*(m^2*n^4) +
    10240*(m^3*n^3) +
    4480*(m^4*n^2) +
    2016*(m^5*n^1) +
    924*(m^6*n^0)

def lost (m n : Nat) : Nat :=
  449839104*(m^7*n^6) +
    98402304*(m^8*n^5) +
    32800768*(m^9*n^4) +
    12300288*(m^10*n^3) +
    4892160*(m^11*n^2) +
    2018016*(m^12*n^1) +
    853776*(m^13*n^0)

set_option maxHeartbeats 2000000

theorem identity (m n : Nat) :
    2*n*(radial m n)^2+lost m n=2*262144^2*n^13+m*(radial m n)^2 := by
  unfold radial lost
  grind

private theorem monomial_le (m n i j : Nat) (h : m≤n) :
    m^i*n^j≤n^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h i)

theorem loss_bound (m n : Nat) (mn : m≤n) : lost m n≤601106416*n^13 := by
  have b7 : m^7*n^6≤n^13 := monomial_le m n 7 6 mn
  have b8 : m^8*n^5≤n^13 := monomial_le m n 8 5 mn
  have b9 : m^9*n^4≤n^13 := monomial_le m n 9 4 mn
  have b10 : m^10*n^3≤n^13 := monomial_le m n 10 3 mn
  have b11 : m^11*n^2≤n^13 := monomial_le m n 11 2 mn
  have b12 : m^12*n^1≤n^13 := monomial_le m n 12 1 mn
  have b13 : m^13*n^0≤n^13 := monomial_le m n 13 0 mn
  unfold lost
  omega

/-- Squared norm lies in [2*(9978/10000)^2, 2] after clearing the
homogeneous denominator n^13 and the direction-polynomial scale 8^6. -/
theorem radial_bounds (m n : Nat) (mn : m≤n) :
    (2*n-m)*(radial m n)^2≤2*262144^2*n^13 ∧
    2*9978^2*262144^2*n^13≤10000^2*((2*n-m)*(radial m n)^2) := by
  have old := identity m n
  have err := loss_bound m n mn
  have hsub : 2*n-m+m=2*n := Nat.sub_add_cancel (by omega)
  have hsplit := congrArg (fun u => u*(radial m n)^2) hsub
  change (2*n-m+m)*(radial m n)^2=2*n*(radial m n)^2 at hsplit
  rw [Nat.add_mul] at hsplit
  constructor
  · omega
  · omega

end Erdos41.SixthRationalDirection
#print axioms Erdos41.SixthRationalDirection.identity
#print axioms Erdos41.SixthRationalDirection.radial_bounds
