module

prelude
public import GeometricPriceGrid
public import GeometricSeparation
public import QuarterGeometricScalar

@[expose] public section
namespace Erdos41.QuarterCubicPrice
open QuarterGeometricScalar (A B J M E shift)
open GeometricBinPowers GeometricBinLedger

def grid := GeometricPriceGrid.make A B J M E shift (by decide) (by decide)
  (fun d hd => (QuarterGeometricScalar.safe_of_le d hd).1)
  (fun d hd => ⟨(QuarterGeometricScalar.safe_of_le d hd).2.1,
                 (QuarterGeometricScalar.safe_of_le d hd).2.2.1⟩)

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000

theorem endpoints : grid.K grid.J=511^131072 ∧ grid.K 0=512^131072 := by
  decide +kernel

theorem base_pos : 0<grid.K grid.J := by
  rw [endpoints.1]
  exact Nat.pow_pos (by decide)

/-- The normalized 145965-bit scalar inequality implies the full
geometric signal separation by symbolic cancellation. -/
theorem separates : grid.Separates 5 4 := by
  unfold RationalCubicShell.Grid.Separates
  have normalized := GeometricSeparation.sufficient A B J E 1 QuarterGeometricScalar.Z 5 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [Nat.one_pow,Nat.one_mul] using QuarterGeometricScalar.quarter)
  simpa only [Nat.one_pow,Nat.one_mul] using normalized

/-- A cubic price exceeding 5/4 in every positive integral dilation
of the explicit rank shell. -/
theorem violation (t : Nat) (positive : 0<t) (a : Nat → Nat)
    (inj : ∀i j,4*t*511^131072<i → i≤4*t*512^131072 → 4*t*511^131072<j →
      j≤4*t*512^131072 → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x =>
      ∃i,4*t*511^131072<i ∧ i≤4*t*512^131072 ∧ a i=x)) :
    ∃i,4*t*511^131072<i ∧ i≤4*t*512^131072 ∧ 5*i^3<4*a i := by
  have p : 0<4*t := Nat.mul_pos (by decide) positive
  have b : 0<80*t^3 := Nat.mul_pos (by decide) (Nat.pow_pos positive)
  have e : 4*(80*t^3)=5*(4*t)^3 := by grind
  simpa only [endpoints.1,endpoints.2] using grid.violation 5 4 (4*t) (80*t^3) p b
    (by decide) (by decide) e separates a
    (by simpa only [endpoints.1,endpoints.2] using inj)
    (by simpa only [endpoints.1,endpoints.2] using unique)

end Erdos41.QuarterCubicPrice
#print axioms Erdos41.QuarterCubicPrice.base_pos
#print axioms Erdos41.QuarterCubicPrice.separates
#print axioms Erdos41.QuarterCubicPrice.violation
