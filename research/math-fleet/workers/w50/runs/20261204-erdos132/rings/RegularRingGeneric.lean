import RegularRingRarity
import RegularRingRotation

namespace Erdos132.RegularRingGeneric

open Finset
open OMA.S_erdos_132 (rareDistances)
open Erdos132.TwoRingGeometry (spectrum cross)
open Erdos132.RegularRingCoordinates (chart site)
open Erdos132.RegularRingCross (Model)
open Erdos132.RingCrossCount (Pair direction)
open scoped Classical

attribute [local instance] Erdos132.RegularRingCoordinates.rootsFintype

/-- Equal cross distances have one angular quotient at a nonexceptional
rotation. Each such quotient occurs on at most gcd(n,m) physical pairs. -/
theorem fiber (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (rotation : P.phase^(2*n.lcm m) ≠ 1) (d : ℝ) :
    (cross (P.outer n) (P.inner m) d).card ≤ n.gcd m := by
  apply P.cross_fiber_transfer n m (n.gcd m) d
  intro S same
  exact Erdos132.RegularRingRotation.generic_fiber S P.phase_unit rotation P.ratio_pos.ne' same

/-- With arbitrary unequal radii, every rotation except the finitely many
2*lcm(n,m)-th roots gives at least one rare distance per four sites. -/
theorem model_quarter (P : Model) {n m : ℕ} [NeZero n] [NeZero m] (order : m ≤ n)
    (rotation : P.phase^(2*n.lcm m) ≠ 1) :
    2*n ≤ 2*(rareDistances (P.outer n ∪ P.inner m)).card+m ∧
      n+m ≤ 4*(rareDistances (P.outer n ∪ P.inner m)).card := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne m)
  have small : n.gcd m ≤ m := Nat.le_of_dvd pos (Nat.gcd_dvd_right n m)
  have nc := Erdos132.RegularRingCoordinates.polygon_card n P.center P.outerScale P.outer_ne
  have mc := Erdos132.RegularRingCoordinates.polygon_card m P.center P.base P.base_ne
  change (P.outer n).card = n at nc
  change (P.inner m).card = m at mc
  have cap := Erdos132.TwoRingGeometry.cross_mass_bound (P.disjoint n m) (chart P.center)
    ‖P.outerScale‖ (Erdos132.RegularRingCoordinates.polygon_circle n P.center P.outerScale P.outer_ne)
    (n.gcd m) (by simpa only [mc] using small) (fun d _ => fiber P n m rotation d)
  rw [nc,mc] at cap
  exact Erdos132.RegularRingRotation.generic_budget order pos cap
    (Erdos132.RegularRingRarity.inner_spectrum_twice m P.center P.base P.base_ne)

end Erdos132.RegularRingGeneric
#print axioms Erdos132.RegularRingGeneric.fiber
#print axioms Erdos132.RegularRingGeneric.model_quarter
