module
prelude
public import GeometricPriceGrid
public import GeometricSeparation
public import FiniteUnitCubicHorizon

@[expose] public section
namespace Erdos41.FifteenFourteenthsPrice
open UnitGeometricScalar (A B bins maxOffset power shift)

def grid := GeometricPriceGrid.make A B bins maxOffset power shift (by decide) (by decide)
  (fun d hd => (UnitGeometricScalar.safe_of_le d hd).1)
  (fun d hd => ⟨(UnitGeometricScalar.safe_of_le d hd).2.1,
                (UnitGeometricScalar.safe_of_le d hd).2.2.1⟩)

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

theorem scalar : 15*UnitGeometricScalar.upper < 14*UnitGeometricScalar.lower := by decide +kernel

theorem separates : grid.Separates 15 14 := by
  unfold RationalCubicShell.Grid.Separates
  have structural := GeometricSeparation.sufficient A B bins power 1 UnitGeometricScalar.numerator 15 14
    (by decide) (by decide) (by decide) (by decide) UnitGeometricScalar.smoothing
    (by simpa only [Nat.one_pow,Nat.one_mul] using scalar)
  simpa only [Nat.one_pow,Nat.one_mul] using structural

theorem endpoints : grid.K grid.J=64^8192 ∧ grid.K 0=65^8192 := FiniteUnitCubicHorizon.endpoints

theorem cofinal (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃i,n<i ∧ 15*(i+1)^3<14*f i :=
  grid.cofinal 15 14 (by decide) (by decide)
    (by rw [endpoints.1];exact Nat.pow_pos (by decide)) separates f inj unique n

private theorem widen (i j x y : Nat) (cap : 44*j≤45*i)
    (high : 15*i^3<14*x) (xy : x≤y) : j^3<y := by
  have span := Nat.pow_le_pow_left cap 3
  rw [Nat.mul_pow,Nat.mul_pow] at span
  have price : 14*(45:Nat)^3≤15*44^3 := by decide
  apply Nat.lt_of_mul_lt_mul_left (a:=14*44^3)
  calc (14*44^3)*j^3 = 14*(44^3*j^3) := by ac_rfl
       _ ≤ 14*(45^3*i^3) := Nat.mul_le_mul_left _ span
       _ = (14*45^3)*i^3 := by ac_rfl
       _ ≤ (15*44^3)*i^3 := Nat.mul_le_mul_right _ price
       _ = 44^3*(15*i^3) := by ac_rfl
       _ < 44^3*(14*x) := Nat.mul_lt_mul_of_pos_left high (by decide)
       _ = (14*44^3)*x := by ac_rfl
       _ ≤ (14*44^3)*y := Nat.mul_le_mul_left _ xy

/-- Every increasing B₃ sequence has arbitrarily late intervals containing
at least (i+1)/44 further ranks on which it exceeds the unit cubic. -/
theorem blocks (f : Nat → Nat) (mono : ∀i j,i≤j → f i≤f j) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃i,n<i ∧ ∀j,i≤j → j≤i+(i+1)/44 → (j+1)^3<f j := by
  obtain ⟨i,hi,fast⟩ := cofinal f inj unique n
  refine ⟨i,hi,?_⟩
  intro j lo hi
  exact widen (i+1) (j+1) (f i) (f j) (by omega) fast (mono i j lo)

end Erdos41.FifteenFourteenthsPrice
#print axioms Erdos41.FifteenFourteenthsPrice.scalar
#print axioms Erdos41.FifteenFourteenthsPrice.separates
#print axioms Erdos41.FifteenFourteenthsPrice.cofinal
#print axioms Erdos41.FifteenFourteenthsPrice.blocks
