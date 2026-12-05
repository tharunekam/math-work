module

prelude
public import ChargedCubicShell
public import GeometricSeparation
public import GeometricPriceGrid
public import ChargedDiagonalLedger
public import RmsGeometricScalar

@[expose] public section
namespace Erdos41.RmsCubicPrice
open RmsGeometricScalar (A B J M E D shift coefficients)
open GeometricBinPowers GeometricBinLedger

def baseGrid := GeometricPriceGrid.make A B J M E shift (by decide) (by decide)
  (fun d hd => (RmsGeometricScalar.safe_of_le d hd).1)
  (fun d hd => ⟨(RmsGeometricScalar.safe_of_le d hd).2.1,(RmsGeometricScalar.safe_of_le d hd).2.2.1⟩)

/-- The physical and rank geometry is independent of the choice of pair
coefficients. Only the signal and its charge budget change. -/
def grid : ChargedCubicShell.Grid where
  J := baseGrid.J
  K := baseGrid.K
  C := fun j => D^2*(baseGrid.W j)^4
  V := GeometricPairCoefficients.pair M baseGrid.W coefficients
  T := baseGrid.T
  G := baseGrid.G
  selection := baseGrid.selection
  H := baseGrid.H
  top := baseGrid.top
  maxFourth := D^2*baseGrid.maxFourth
  Q := D^2*baseGrid.Q
  testCost := baseGrid.testCost
  lowSignal := ((A^4-B^4)^2*monomial A B (8*J-8-E) (8*J))*
    ChargedDiagonalLedger.diagonalSum A B J M E shift coefficients
  K_down := baseGrid.K_down
  G_up := baseGrid.G_up
  maximum := by
    intro j hj
    have h := baseGrid.maximum j hj
    rw [←cast_pow] at h
    exact Nat.mul_le_mul_left (D^2) (Int.ofNat_le.mp h)
  budget := by
    intro j _ k _
    exact GeometricPairCoefficients.budget M D baseGrid.W coefficients
      (fun d hd => (RmsGeometricScalar.safe_of_le d hd).2.2.2.2) j k
  fits := baseGrid.fits
  selected := baseGrid.selected
  cube := baseGrid.cube
  charge := by
    simp only [GeometricPairCoefficients.charge_mass,baseGrid.quartic,cast_mul]
  norm := baseGrid.norm
  lower := ChargedDiagonalLedger.signal_lower A B J M E shift coefficients (by decide)
    (fun d hd => ⟨(RmsGeometricScalar.safe_of_le d hd).2.1,(RmsGeometricScalar.safe_of_le d hd).2.2.1⟩)

set_option maxRecDepth 65536
set_option maxHeartbeats 140000000

theorem endpoints : grid.K grid.J=511^262144 ∧ grid.K 0=512^262144 := by
  decide +kernel

/-- The 221581-bit normalized inequality implies the full closed-sum
comparison by cancellation of the common geometric powers. -/
theorem separates : grid.Separates 3 2 := by
  unfold ChargedCubicShell.Grid.Separates
  exact GeometricSeparation.sufficient A B J E D RmsGeometricScalar.Z 3 2
    (by decide) (by decide) (by decide) (by decide) (by decide) RmsGeometricScalar.three_halves

theorem violation (t : Nat) (positive : 0<t) (a : Nat → Nat)
    (inj : ∀i j,2*t*511^262144<i → i≤2*t*512^262144 → 2*t*511^262144<j →
      j≤2*t*512^262144 → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x =>
      ∃i,2*t*511^262144<i ∧ i≤2*t*512^262144 ∧ a i=x)) :
    ∃i,2*t*511^262144<i ∧ i≤2*t*512^262144 ∧ 3*i^3<2*a i := by
  have p : 0<2*t := Nat.mul_pos (by decide) positive
  have b : 0<12*t^3 := Nat.mul_pos (by decide) (Nat.pow_pos positive)
  have e : 2*(12*t^3)=3*(2*t)^3 := by grind
  simpa only [endpoints.1,endpoints.2] using grid.violation 3 2 (2*t) (12*t^3) p b
    (by decide) (by decide) e separates a
    (by simpa only [endpoints.1,endpoints.2] using inj)
    (by simpa only [endpoints.1,endpoints.2] using unique)

theorem cofinal (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃j,n<j ∧ 3*(j+1)^3<2*f j := by
  apply MovingShellTransfer.cofinal 3 2 (fun t => 2*t*511^262144) (fun t => 2*t*512^262144)
    _ violation f inj unique n
  intro m
  have pos : 0<(511:Nat)^262144 := Nat.pow_pos (by decide)
  have h := Nat.mul_le_mul_left (2*(m+2)) (Nat.succ_le_of_lt pos)
  simp only [Nat.mul_one] at h
  omega

end Erdos41.RmsCubicPrice
#print axioms Erdos41.RmsCubicPrice.separates
#print axioms Erdos41.RmsCubicPrice.violation
#print axioms Erdos41.RmsCubicPrice.cofinal
