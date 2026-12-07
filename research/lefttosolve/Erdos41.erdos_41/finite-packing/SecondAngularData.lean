module
prelude
public import SecondAngularEndpoints
public import RefinedEllipticScalar

@[expose] public section
namespace Erdos41.SecondAngularData

def A : Nat := 2^32
def B : Nat := A-1
def J : Nat := 2^76
def M : Nat := 30*A
def z : Nat := 4^30
def radius : Nat := 2^35
def kept : Nat := radius-3

def F : Nat := 36977623178
def V : Nat := 8
def R := (A^4-B^4)^4
def X := B^6*(J-M-A)
def Y := A^6
def cost := radius^2*(8*J*(A^4-B^4)+16*A^4)*(J*(A^12-B^12)+2*A^12)
def p : Nat := 1544247915653983
def q : Nat := 1000000000000000

theorem separation : p*cost*(Y*V)^2<q*R*(2*kept^2*(X*F)^2) := by decide +kernel

private theorem tail (b a m k z : Nat) (aa : b+1=a) (zz : 4^k=z)
    (long : k*(b+1)≤m+1) : z*(b^2)^(m+1)≤(a^2)^(m+1) := by
  subst a; subst z
  exact GeometricOffsetPowers.tail b k (m+1) long

theorem endpoints :
    F*(8*(A^2)^(9*M)) ≤ 8*GeometricCellOrientation.oriented (SecondAngularOffset.weight (B^2) (A^2) M) (M+1) := by
  apply SecondAngularEndpoints.oriented_lower (B^2) (A^2) M z 2147483648 715827883 238609294 429496731 306783379 F
  · decide +kernel
  · decide +kernel
  · exact tail B A M 30 z (by decide) (by decide) (by decide +kernel)
  all_goals first | (unfold SecondAngularEndpoints.low; decide +kernel) | (unfold SecondAngularEndpoints.high; decide +kernel) | decide +kernel

end Erdos41.SecondAngularData
#print axioms Erdos41.SecondAngularData.endpoints
#print axioms Erdos41.SecondAngularData.separation
