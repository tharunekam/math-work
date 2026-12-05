module

prelude
public import RationalCubicShell

@[expose] public section
namespace Erdos41.GeometricPriceGrid
open CubicGeometricCertificate GeometricBinPowers GeometricBinLedger

/-- Instantiate the abstract rational-price grid from an integral
geometric progression and a bounded diagonal shift for each offset. -/
def make (A B J M E : Nat) (s : Nat → Nat) (base : B≤A) (budget : E≤8*J-8)
    (safe : ∀d≤M,B^(12*s d)*(A^(12*d)+B^(12*d))≤A^(12*(s d+d)))
    (terms : ∀d≤M,4*d+6*s d≤E ∧ 2*d+6*s d≤E) : RationalCubicShell.Grid where
  J := J
  K := down A B J 4
  W := up A B J 1
  T := down A B J 12
  G := up A B J 6
  selection := geometricLevel J s M
  H := down A B J 12 J
  top := 2*down A B J 12 0
  maxFourth := (up A B J 1 J)^4
  Q := J*((A^4-B^4)*monomial A B (4*(J-1)) (4*J))
  testCost := J*((A^12-B^12)*monomial A B (12*(J-1)) (12*J))+2*monomial A B (12*J) (12*J)
  lowSignal := ((A^4-B^4)^2*monomial A B (8*J-8-E) (8*J))*diagonalSum A B J M E s
  K_down := decreasing A B J 4 base
  G_up := increasing A B J 6 base
  maximum := by
    intro j hj
    have u := increasing A B J 1 base j J (by omega) (Nat.le_refl _)
    rw [←cast_pow]
    exact Int.ofNat_le.mpr (Nat.pow_le_pow_left u 4)
  fits := by
    intro j hj k hk
    have l := decreasing A B J 12 base 0 j (by omega) (by omega)
    have r := decreasing A B J 12 base 0 k (by omega) (by omega)
    omega
  selected := fun j hj k hk u eq => level_admissible A B J M s safe j k hj hk u eq
  cube := GeometricBinPowers.cube A B J
  quartic := quartic_eq A B J
  norm := norm_eq A B J
  lower := signal_lower A B J M E s budget terms

end Erdos41.GeometricPriceGrid
#print axioms Erdos41.GeometricPriceGrid.make
