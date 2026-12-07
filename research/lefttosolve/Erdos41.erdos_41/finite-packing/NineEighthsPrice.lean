module
prelude
public import GeometricPriceGrid
public import GeometricSeparation
public import UnitGeometricScalar
public import NineEighthsScalar

@[expose] public section
namespace Erdos41.NineEighthsPrice
open GeometricBinPowers

/-- Only the number of rank bins changes from the original 65/64 grid.
The complete checked table of admissible shifts and exponents is reused. -/
def grid := GeometricPriceGrid.make 65 64 68086 160 664 UnitGeometricScalar.shift
  (by decide) (by decide)
  (fun d hd => (UnitGeometricScalar.safe_of_le d hd).1)
  (fun d hd => ⟨(UnitGeometricScalar.safe_of_le d hd).2.1,
                (UnitGeometricScalar.safe_of_le d hd).2.2.1⟩)

theorem endpoints : grid.K grid.J=64^272344 ∧ grid.K 0=65^272344 := by
  change down 65 64 68086 4 68086=_ ∧ down 65 64 68086 4 0=_
  simp only [down,monomial,Nat.sub_self,Nat.sub_zero,Nat.mul_zero,Nat.pow_zero,
    Nat.one_mul,Nat.mul_one,show (4:Nat)*68086=272344 by decide]

theorem separates : grid.Separates 9 8 := by
  unfold RationalCubicShell.Grid.Separates
  have normalized := GeometricSeparation.sufficient 65 64 68086 664 1
    (NineEighthsScalar.Z 68086) 9 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [Nat.one_pow,Nat.one_mul] using NineEighthsScalar.nine)
  simpa only [Nat.one_pow,Nat.one_mul] using normalized

theorem cofinal (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃i,n<i ∧ 9*(i+1)^3<8*f i :=
  grid.cofinal 9 8 (by decide) (by decide)
    (by rw [endpoints.1];exact Nat.pow_pos (by decide)) separates f inj unique n

end Erdos41.NineEighthsPrice
#print axioms Erdos41.NineEighthsPrice.endpoints
#print axioms Erdos41.NineEighthsPrice.separates
#print axioms Erdos41.NineEighthsPrice.cofinal
