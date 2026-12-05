module

prelude
public import RmsCubicPrice
public import IntegerBinRounding

@[expose] public section
namespace Erdos41.ShortRmsCalibration
open GeometricBinPowers GeometricBinLedger
open RmsGeometricScalar (A B J)
open IntegerBinRounding (shrink)

abbrev sourceGrid := RmsCubicPrice.grid
def R : Nat := 65536
def divisor := sourceGrid.K sourceGrid.J/2^2250
def K := shrink divisor sourceGrid.K
def T := shrink (divisor^3) sourceGrid.T
def H := T sourceGrid.J
def Q := (R+1)*sourceGrid.Q/(R*divisor)+1
def testCost := (R+1)*sourceGrid.testCost/(R*divisor^3)+1
def lowSignal := (R-1)^2*sourceGrid.lowSignal/(R*divisor)^2

set_option maxRecDepth 65536
set_option maxHeartbeats 160000000

theorem divisor_pos : 0<divisor := by decide +kernel

theorem room_at_end :
    R*divisor≤(A^4-B^4)*B^(4*(J-1)) ∧
    R*divisor^3≤(A^12-B^12)*B^(12*(J-1)) := by decide +kernel

/-- Closed-form minima of the unrounded rank and physical bin widths. -/
private theorem minimum_width (A B J e j : Nat) (base : B≤A) (index : j<J) :
    (A^e-B^e)*B^(e*(J-1))≤down A B J e j-down A B J e (j+1) := by
  rw [GeometricBinPowers.width A B J e j index]
  apply Nat.mul_le_mul_left
  have exp : J-1=(J-(j+1))+j := by omega
  rw [exp,Nat.mul_add,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left base _)

theorem rank_room (j : Nat) (hj : j<sourceGrid.J) :
    R*divisor≤sourceGrid.K j-sourceGrid.K (j+1) :=
  Nat.le_trans room_at_end.1 (minimum_width A B J 4 j (by decide) hj)

theorem physical_room (j : Nat) (hj : j<sourceGrid.J) :
    R*divisor^3≤sourceGrid.T j-sourceGrid.T (j+1) :=
  Nat.le_trans room_at_end.2 (minimum_width A B J 12 j (by decide) hj)

theorem T_down (j k : Nat) (jk : j≤k) (kj : k≤sourceGrid.J) :
    sourceGrid.T k≤sourceGrid.T j := by
  rw [←sourceGrid.cube k,←sourceGrid.cube j]
  exact Nat.pow_le_pow_left (sourceGrid.K_down j k jk kj) 3

theorem endpoints : K sourceGrid.J=2^2250 ∧ K 0≤2^2990 := by decide +kernel

/-- The direct strict inequality with rounded integer upper budgets for
charge and test norm and a rounded integer lower budget for the signal. -/
theorem numerical : 3*(GeometricDilation.naturalNoise H (K 0) Q sourceGrid.maxFourth*testCost)<
    2*(H*lowSignal)^2 := by decide +kernel

end Erdos41.ShortRmsCalibration
#print axioms Erdos41.ShortRmsCalibration.rank_room
#print axioms Erdos41.ShortRmsCalibration.physical_room
#print axioms Erdos41.ShortRmsCalibration.endpoints
#print axioms Erdos41.ShortRmsCalibration.numerical
