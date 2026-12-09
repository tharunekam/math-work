import FiveDoubleCoverEmbedding
import FiveDoubleCoverHomExt

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- The original coordinate functions in the actual curve fraction field
satisfy its equation. The ordinate is nonzero, and the abscissa differs
from every scalar, as required by the pointed reciprocal chart. -/
theorem fraction_curve_coordinates {K F : Type*} [Field K] [Field F]
    (P : K[X]) [IsDomain (doubleCover P)]
    [Algebra (doubleCover P) F] [IsFractionRing (doubleCover P) F] :
    let g := algebraMap (doubleCover P) F
    let c := curveConstants (F := F) P
    let U := g (xcoord P)
    let W := g (ycoord P)
    W ^ 2 = (P.map c).eval U ∧ W ≠ 0 ∧ ∀ r : K, U - c r ≠ 0 := by
  let g := algebraMap (doubleCover P) F
  let c := curveConstants (F := F) P
  let U := g (xcoord P)
  let W := g (ycoord P)
  have polynomials :
      g.comp (algebraMap K[X] (doubleCover P)) = Polynomial.eval₂RingHom c U := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [c, curveConstants, scalar]
    · simp [U, xcoord]
  have evaluation (Q : K[X]) :
      g (algebraMap K[X] (doubleCover P) Q) = (Q.map c).eval U := by
    simpa only [Polynomial.eval_map] using RingHom.congr_fun polynomials Q
  have square : (ycoord P) ^ 2 = algebraMap K[X] (doubleCover P) P := by
    change (QuadraticAlgebra.omega : doubleCover P) ^ 2 = _
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
    rfl
  have equation : W ^ 2 = (P.map c).eval U := by
    calc
      W ^ 2 = g ((ycoord P) ^ 2) := (map_pow g _ _).symm
      _ = g (algebraMap K[X] (doubleCover P) P) := congrArg g square
      _ = _ := evaluation P
  have ordinate : W ≠ 0 := by
    intro h
    have zero : ycoord P = 0 :=
      IsFractionRing.injective (doubleCover P) F (by simpa only [map_zero] using h)
    have im := congrArg QuadraticAlgebra.im zero
    simpa [ycoord] using im
  letI : Algebra K F := c.toAlgebra
  have transcendental : Transcendental K U := fraction_abscissa_transcendental P
  refine ⟨equation, ordinate, ?_⟩
  intro r equality
  apply transcendental
  have scalar : U = c r := sub_eq_zero.mp equality
  rw [scalar]
  exact isAlgebraic_algebraMap r

#print axioms fraction_curve_coordinates
end
end BealCM.FiveFibre.GeometricOdd
