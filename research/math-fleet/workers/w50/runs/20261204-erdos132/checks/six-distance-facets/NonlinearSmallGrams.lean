import PlanarGram
import Mathlib.Tactic

namespace Erdos132.SmallNormalizedGram
open Erdos132.PlanarGram (Plane sqDist gramPolynomial gram_eq_zero)

private def digit (w i j : Nat) : Nat := w / 8^(i*(23-i)/2+j-i-1) % 8
private def atEdge (values : List ℝ) (w i j : Nat) := (values[digit w i j]?).getD 0

def Normalized (p : Nat → Plane) (L : ℝ) (w : Nat) (values : List ℝ) : Prop :=
  ∀ i j, i<j → j<12 → sqDist (p i) (p j)=L*atEdge values w i j

private theorem homogeneous (L a b c d e f : ℝ) :
    gramPolynomial (L*a) (L*b) (L*c) (L*d) (L*e) (L*f) = L^3*gramPolynomial a b c d e f := by
  unfold gramPolynomial
  ring

private theorem measured_minor {p : Nat → Plane} {L : ℝ} {w : Nat} {values : List ℝ}
    (model : Normalized p L w values) (nz : L≠0) (a b c d : Nat) (order : a<b ∧ b<c ∧ c<d ∧ d<12) :
    gramPolynomial (atEdge values w a b) (atEdge values w a c) (atEdge values w a d)
      (atEdge values w b c) (atEdge values w b d) (atEdge values w c d)=0 := by
  have proof := gram_eq_zero (p a) (p b) (p c) (p d)
  obtain ⟨ab,bc,cd,lim⟩ := order
  rw [model a b ab (by omega),model a c (by omega) (by omega),model a d (by omega) lim,
    model b c bc (by omega),model b d (by omega) lim,model c d cd lim,homogeneous] at proof
  exact (mul_eq_zero.mp proof).resolve_left (pow_ne_zero _ nz)

theorem word_nine_physical (p : Nat → Plane) (L y z : ℝ) (nz : L ≠ 0)
    (model : Normalized p L 269960776705672110622190099634727415671375380426794222854720 [y-1,z+2,3,1,y,z]) :
    y+z=2 ∧ 4*z=1 := by
  have m0 := measured_minor model nz 0 1 4 7 (by decide)
  change gramPolynomial (y-1) (z+2) (1) (3) (y) (z) = 0 at m0
  have m1 := measured_minor model nz 0 1 6 10 (by decide)
  change gramPolynomial (y-1) (1) (z) (z) (z) (z) = 0 at m1
  have m2 := measured_minor model nz 0 3 7 9 (by decide)
  change gramPolynomial (z+2) (1) (y) (y) (z) (y-1) = 0 at m2
  have m3 := measured_minor model nz 0 5 8 9 (by decide)
  change gramPolynomial (3) (y) (y) (z) (z) (z) = 0 at m3
  have m4 := measured_minor model nz 0 1 7 8 (by decide)
  change gramPolynomial (y-1) (1) (y) (y) (y) (z) = 0 at m4
  have m5 := measured_minor model nz 0 3 7 11 (by decide)
  change gramPolynomial (z+2) (1) (z) (y) (y) (z) = 0 at m5
  have m6 := measured_minor model nz 0 1 2 3 (by decide)
  change gramPolynomial (y-1) (y-1) (z+2) (z+2) (y-1) (3) = 0 at m6
  unfold gramPolynomial at m0 m1 m2 m3 m4 m5 m6
  constructor
  · linear_combination ((2:ℝ)/6)*m0 + ((1:ℝ)/6)*m1 + ((2:ℝ)/6)*m2 + ((-2:ℝ)/6)*m4 + ((-1:ℝ)/6)*m5
  · linear_combination ((3:ℝ)/18)*m0 + ((2:ℝ)/18)*m1 + ((10:ℝ)/18)*m2 + ((-9:ℝ)/18)*m4 + ((-1:ℝ)/18)*m6

theorem dodecagon_physical (p : Nat → Plane) (L t y z : ℝ) (nz : L ≠ 0) (positive : 0 < z)
    (model : Normalized p L 254623015858083744418587238998769092747720082412810695189576 [4,-t+y+z,2,t,y,z]) :
    y=1 ∧ z=3 ∧ t^2-4*t+1=0 := by
  have m0 := measured_minor model nz 0 1 8 9 (by decide)
  change gramPolynomial (4) (y) (y) (z) (z) (z) = 0 at m0
  have m1 := measured_minor model nz 0 1 8 11 (by decide)
  change gramPolynomial (4) (y) (z) (z) (y) (y) = 0 at m1
  have m2 := measured_minor model nz 0 4 6 9 (by decide)
  change gramPolynomial (2) (t) (y) (y) (t) (t) = 0 at m2
  have m3 := measured_minor model nz 0 4 6 7 (by decide)
  change gramPolynomial (2) (t) (t) (y) (z) (y) = 0 at m3
  have m4 := measured_minor model nz 0 1 2 4 (by decide)
  change gramPolynomial (4) (-t+y+z) (2) (t) (2) (z) = 0 at m4
  have m5 := measured_minor model nz 0 2 5 11 (by decide)
  change gramPolynomial (-t+y+z) (2) (z) (y) (t) (t) = 0 at m5
  have m6 := measured_minor model nz 0 1 2 3 (by decide)
  change gramPolynomial (4) (-t+y+z) (-t+y+z) (t) (t) (y) = 0 at m6
  have m7 := measured_minor model nz 0 1 2 11 (by decide)
  change gramPolynomial (4) (-t+y+z) (z) (t) (y) (t) = 0 at m7
  have m8 := measured_minor model nz 0 2 4 7 (by decide)
  change gramPolynomial (-t+y+z) (2) (t) (z) (z) (z) = 0 at m8
  have m9 := measured_minor model nz 0 2 5 7 (by decide)
  change gramPolynomial (-t+y+z) (2) (t) (y) (z) (y) = 0 at m9
  have m10 := measured_minor model nz 0 1 8 10 (by decide)
  change gramPolynomial (4) (y) (z) (z) (y) (4) = 0 at m10
  have m11 := measured_minor model nz 0 2 3 4 (by decide)
  change gramPolynomial (-t+y+z) (-t+y+z) (2) (y) (z) (y) = 0 at m11
  have m12 := measured_minor model nz 0 2 4 11 (by decide)
  change gramPolynomial (-t+y+z) (2) (z) (z) (t) (-t+y+z) = 0 at m12
  have m13 := measured_minor model nz 0 2 4 10 (by decide)
  change gramPolynomial (-t+y+z) (2) (z) (z) (2) (t) = 0 at m13
  unfold gramPolynomial at m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13
  have sum : y+z=4 := by
    linear_combination ((2:ℝ)/64)*m0 + ((-4:ℝ)/64)*m1 + ((2:ℝ)/64)*m3 + ((-4:ℝ)/64)*m4 + ((2:ℝ)/64)*m6 + ((-2:ℝ)/64)*m8 + ((-2:ℝ)/64)*m9 + ((1:ℝ)/64)*m10 + ((2:ℝ)/64)*m11 + ((4:ℝ)/64)*m13
  have quadratic : z^2+3*y=12 := by
    linear_combination ((22:ℝ)/192)*m0 + ((-12:ℝ)/192)*m1 + ((-12:ℝ)/192)*m3 + ((18:ℝ)/192)*m6 + ((-4:ℝ)/192)*m8 + ((-12:ℝ)/192)*m9 + ((9:ℝ)/192)*m10 + ((-12:ℝ)/192)*m11
  have root : z*(z-3)=0 := by nlinarith [sum,quadratic]
  have z_eq : z=3 := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_left positive.ne')
  have y_eq : y=1 := by linarith
  have last := measured_minor model nz 0 1 2 3 (by decide)
  change gramPolynomial (4) (-t+y+z) (-t+y+z) (t) (t) (y)=0 at last
  rw [z_eq,y_eq] at last
  unfold gramPolynomial at last
  exact ⟨y_eq,z_eq,by nlinarith only [last]⟩

/-- The centered dodecagon and its one-rim-point deletion have the same
first four squared-distance labels, after their rhombus constraints. -/
theorem centered_root (p q r s : Plane) (L t : ℝ) (nz : L≠0)
    (pq : sqDist p q=L*3) (pr : sqDist p r=L*3) (ps : sqDist p s=L*2)
    (qr : sqDist q r=L*3) (qs : sqDist q s=L*(4-t)) (rs : sqDist r s=L*t) : t^2-4*t+1=0 := by
  have e := gram_eq_zero p q r s
  rw [pq,pr,ps,qr,qs,rs,homogeneous] at e
  have val := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ nz)
  unfold gramPolynomial at val
  nlinarith only [val]

end Erdos132.SmallNormalizedGram
#print axioms Erdos132.SmallNormalizedGram.word_nine_physical
#print axioms Erdos132.SmallNormalizedGram.dodecagon_physical
#print axioms Erdos132.SmallNormalizedGram.centered_root
