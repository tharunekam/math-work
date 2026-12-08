import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination

namespace Erdos132.PuncturedPolygonCompletion
open Finset
open scoped ComplexConjugate

private theorem product_of_dist {u v a b : ℂ} (same : dist u v=dist a b) :
    (u-v)*(conj u-conj v)=(a-b)*(conj a-conj b) := by
  simp only [dist_eq_norm] at same
  have e := congrArg (fun t : ℝ => t^2) same
  change ‖u-v‖^2=‖a-b‖^2 at e
  rw [Complex.sq_norm, Complex.sq_norm] at e
  simpa only [← Complex.mul_conj, map_sub] using congrArg Complex.ofReal e

private theorem perpendicular {u v o x y U V O X Y : ℂ} (separate : u≠v)
    (radial : (u-o)*(U-O)=(v-o)*(V-O))
    (first : (u-x)*(U-X)=(u-y)*(U-Y))
    (second : (v-x)*(V-X)=(v-y)*(V-Y)) :
    (y-x)*(U-O)-(Y-X)*(v-o)=0 := by
  have line : (Y-X)*(u-v)+(y-x)*(U-V)=0 := by linear_combination first-second
  have prod : (u-v)*((y-x)*(U-O)-(Y-X)*(v-o))=0 := by
    linear_combination (y-x)*radial-(v-o)*line
  exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr separate)

/-- Three distinct sites on a single circle distinguish any two further
points by their three distances. Their radii around the points may differ. -/
theorem three_circular_pins {a b c o x y : ℂ} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (radiusB : dist a o=dist b o) (radiusC : dist a o=dist c o)
    (atA : dist a x=dist a y) (atB : dist b x=dist b y) (atC : dist c x=dist c y) :
    x=y := by
  have alongB := perpendicular ab (product_of_dist radiusB) (product_of_dist atA) (product_of_dist atB)
  have alongC := perpendicular ac (product_of_dist radiusC) (product_of_dist atA) (product_of_dist atC)
  have prod : (conj y-conj x)*(b-c)=0 := by linear_combination alongC-alongB
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr bc))
  simpa using congrArg (starRingEnd ℂ) eq.symm

noncomputable def valence (A : Finset ℂ) (p : ℂ) (r : ℝ) : Nat := by
  classical
  exact (A.filter (fun q => dist p q=r)).card

/-- Equal incident counts at the missing-point distances force an extension
of a punctured polygon to restore its missing vertex. Three surviving pins
on a common circle suffice; no predetermined winding is needed. -/
theorem restore_by_valence (S : Finset ℂ) {x y o a b c : ℂ} (missing : x∉S)
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (radiusB : dist a o=dist b o) (radiusC : dist a o=dist c o)
    (same : ∀ p∈S, valence (insert y S) p (dist p x)=valence (insert x S) p (dist p x)) :
    x=y := by
  classical
  have locate (p : ℂ) (hp : p∈S) : dist p x=dist p y := by
    by_contra bad
    have eq := same p hp
    have absent : x∉S.filter (fun q => dist p q=dist p x) :=
      fun h => missing (mem_filter.mp h).1
    simp [valence,filter_insert,bad.symm,absent] at eq
  exact three_circular_pins ab ac bc radiusB radiusC (locate a ha) (locate b hb) (locate c hc)

end Erdos132.PuncturedPolygonCompletion
#print axioms Erdos132.PuncturedPolygonCompletion.three_circular_pins
#print axioms Erdos132.PuncturedPolygonCompletion.restore_by_valence
