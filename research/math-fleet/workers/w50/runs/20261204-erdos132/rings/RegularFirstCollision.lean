import RegularSectorValues

namespace Erdos132.RegularFirstCollision

open Erdos132.RegularChordOrder (sqChord)
open Erdos132.RegularCyclotomicCosine (zeta)
open Erdos132.PolygonPolynomial (Expr)
open Erdos132.PolygonResiduePairs (Sector fixedSector crossSector firstCos firstConstant)
open Erdos132.SmallRingWitnessData (Witness)
open Erdos132.RegularSectorValues (cross_sector_value fixed_sector_value)

/-- The serialized first equality is exactly the monic quadratic required by
certified_rows. The squared values in the statement are actual real chord values. -/
theorem first_quadratic_iff {n p : ℕ} (w : Witness) (hn : 2 ≤ n) (hp : p ≤ 1)
    (hs : 2 ≤ w.fixedOrder) (hsn : w.fixedOrder ∣ n)
    (crossRow : 2*w.crossIndex+p ≤ n) (fixedRow : 2*(w.internalIndex+1) ≤ w.fixedOrder) (r : ℝ) :
    ((r:ℂ)^2-(firstCos n p w).value (zeta n)*(r:ℂ)+(firstConstant n w).value (zeta n)=0) ↔
      sqChord n p r 1 w.crossIndex = sqChord w.fixedOrder 0 1 1 (w.internalIndex+1) := by
  let c := sqChord n p r 1 w.crossIndex
  let f := sqChord w.fixedOrder 0 1 1 (w.internalIndex+1)
  have identity : (r:ℂ)^2-(firstCos n p w).value (zeta n)*(r:ℂ)+(firstConstant n w).value (zeta n)
      = (c:ℂ)-(f:ℂ) := by
    dsimp only [c,f]
    rw [←cross_sector_value (m := n) hn hp crossRow r,
      ←fixed_sector_value hs (by omega : 0<n) hsn fixedRow r]
    simp only [Sector.magnitude,crossSector,fixedSector,firstCos,firstConstant,Expr.value]
    push_cast
    ring
  rw [identity,sub_eq_zero]
  exact Complex.ofReal_inj

theorem first_quadratic_of_collision {n p : ℕ} (w : Witness) (hn : 2 ≤ n) (hp : p ≤ 1)
    (hs : 2 ≤ w.fixedOrder) (hsn : w.fixedOrder ∣ n)
    (crossRow : 2*w.crossIndex+p ≤ n) (fixedRow : 2*(w.internalIndex+1) ≤ w.fixedOrder) (r : ℝ)
    (collision : sqChord n p r 1 w.crossIndex = sqChord w.fixedOrder 0 1 1 (w.internalIndex+1)) :
    (r:ℂ)^2-(firstCos n p w).value (zeta n)*(r:ℂ)+(firstConstant n w).value (zeta n)=0 :=
  (first_quadratic_iff w hn hp hs hsn crossRow fixedRow r).2 collision

theorem sqChord_comm (n p : ℕ) (r s : ℝ) (k : ℕ) : sqChord n p r s k = sqChord n p s r k := by
  unfold sqChord
  ring

theorem first_quadratic_of_swapped_collision {n p : ℕ} (w : Witness) (hn : 2 ≤ n) (hp : p ≤ 1)
    (hs : 2 ≤ w.fixedOrder) (hsn : w.fixedOrder ∣ n)
    (crossRow : 2*w.crossIndex+p ≤ n) (fixedRow : 2*(w.internalIndex+1) ≤ w.fixedOrder) (r : ℝ)
    (collision : sqChord n p 1 r w.crossIndex = sqChord w.fixedOrder 0 1 1 (w.internalIndex+1)) :
    (r:ℂ)^2-(firstCos n p w).value (zeta n)*(r:ℂ)+(firstConstant n w).value (zeta n)=0 :=
  (first_quadratic_iff w hn hp hs hsn crossRow fixedRow r).2
    ((sqChord_comm n p r 1 _).trans collision)

end Erdos132.RegularFirstCollision

#print axioms Erdos132.RegularFirstCollision.first_quadratic_iff
#print axioms Erdos132.RegularFirstCollision.first_quadratic_of_collision
#print axioms Erdos132.RegularFirstCollision.sqChord_comm
#print axioms Erdos132.RegularFirstCollision.first_quadratic_of_swapped_collision
