module
prelude
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.FirstCellNormalizedScalar

def A : Nat := 8192
def B : Nat := 8191
def J : Nat := 2^30
def M : Nat := 10*A
def z : Nat := 4^10
def radius : Nat := 10000
def kept : Nat := 9976

def endDen (a b z : Nat) := 30*(b-a)*z
def endNum (a b z : Nat) := 2*a*(32*z-35)-endDen a b z

def F := endNum (B^2) (A^2) z
def V := endDen (B^2) (A^2) z
def R := (A^4-B^4)^4
def X := B^6*(J-M-A)
def Y := A^6
def cost := radius^2*(8*J*(A^4-B^4)+16*A^4)*(J*(A^12-B^12)+2*A^12)

theorem endpoint : F=4501980121759674 ∧ V=515364618240 := by decide +kernel

/-- Short scalar inequality with the exact one-cell endpoint 35/30. -/
theorem separation :
    1506577056202085*cost*(Y*V)^2 < 1000000000000000*R*(2*kept^2*(X*F)^2) := by
  decide +kernel

theorem strict_above_three_halves :
    3*cost*(Y*V)^2 < 2*R*(2*kept^2*(X*F)^2) := by decide +kernel

end Erdos41.FirstCellNormalizedScalar
#print axioms Erdos41.FirstCellNormalizedScalar.endpoint
#print axioms Erdos41.FirstCellNormalizedScalar.separation
#print axioms Erdos41.FirstCellNormalizedScalar.strict_above_three_halves
