import Mathlib

/-! Algebraic certificates for the lattice-slice formula. The lattice
bijection, integer division count and geometry remain separate. -/
namespace Erdos552.SignedOrbitLattice

theorem basis_forward (a b x y : ℤ) :
    (a+b)*(a*x-b*y)+b*(b*x+(a+b)*y) = (a*a+a*b+b*b)*x ∧
    -b*(a*x-b*y)+a*(b*x+(a+b)*y) = (a*a+a*b+b*b)*y := by
  constructor <;> ring

theorem basis_inverse (a b u v : ℤ) :
    a*((a+b)*u+b*v)-b*(-b*u+a*v) = (a*a+a*b+b*b)*u ∧
    b*((a+b)*u+b*v)+(a+b)*(-b*u+a*v) = (a*a+a*b+b*b)*v := by
  constructor <;> ring

theorem width_identity (a b : ℤ) :
    (a+2*b)^2 = 4*(a*a+a*b+b*b)-3*a*a := by
  ring

theorem slice_equiv (a b x y L p : ℤ) :
    (1 ≤ a*x-b*y ∧ a*x-b*y ≤ L ∧
     1 ≤ b*x+(a+b)*y ∧ b*x+(a+b)*y ≤ L ∧
     L+1 ≤ (a*x-b*y)+(b*x+(a+b)*y) ∧
     (a*x-b*y)+(b*x+(a+b)*y) ≤ p-L-1) ↔
    (a*x-L ≤ b*y ∧ b*y ≤ a*x-1 ∧
     1-b*x ≤ (a+b)*y ∧ (a+b)*y ≤ L-b*x ∧
     L+1-(a+b)*x ≤ a*y ∧ a*y ≤ p-L-1-(a+b)*x) := by
  have hs : (a*x-b*y)+(b*x+(a+b)*y) = (a+b)*x+a*y := by ring
  rw [hs]
  omega

end Erdos552.SignedOrbitLattice

#print axioms Erdos552.SignedOrbitLattice.basis_forward
#print axioms Erdos552.SignedOrbitLattice.basis_inverse
#print axioms Erdos552.SignedOrbitLattice.width_identity
#print axioms Erdos552.SignedOrbitLattice.slice_equiv
