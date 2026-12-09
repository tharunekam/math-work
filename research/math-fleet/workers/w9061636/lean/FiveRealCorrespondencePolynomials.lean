import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace BealCM.RealCorrespondence

section PolynomialIdentities
variable {R : Type*} [CommRing R]

/-- The integral two-parameter Frey sextic. -/
def freyValue (A B x : R) : R :=
  x ^ 6 + 10 * A * x ^ 3 + 12 * B * x + 5 * A ^ 2

/-- The normalized Hilbert modular family of discriminant five. -/
def kumarMukamelValue (p q t : R) : R :=
  t ^ 6 + 2 * p * t ^ 5 + 10 * q * t ^ 3 + 10 * q ^ 2 * t -
    5 * (p - 1) * q ^ 2

/-- The quadratic correspondence on the integral Frey family. -/
def correspondence (A r s v z : R) : R :=
  4 * s ^ 2 * z ^ 2 +
    (-(r + 1) * v + (r - 3) * s ^ 3 + (r + 5) * A) * z +
    (r - 1) * s * v + (r - 1) * s ^ 4 + (3 * r + 5) * A * s

/-- Equation (6.2) of Kumar and Mukamel in its full parameter family. -/
def kumarMukamelCorrespondence (p q r t u x : R) : R :=
  (2 * t - p) * (4 * t + (3 + r) * p) * x ^ 2 +
    (2 * (-r - 1) * u + r * (2 * t ^ 3 - 2 * p * t ^ 2 + p ^ 2 * t + 2 * q) -
      (6 * t ^ 3 - 6 * p * t ^ 2 - p ^ 2 * t - 10 * q)) * x -
    2 * ((1 - r) * t - p) * u +
    r * (2 * t ^ 4 - p ^ 2 * t ^ 2 + 6 * q * t - 4 * p * q) -
    (2 * t ^ 4 - 2 * p * t ^ 3 + 3 * p ^ 2 * t ^ 2 - 10 * q * t + 10 * p * q)

theorem frey_scale_to_kumar_mukamel (A B a t : R)
    (parameter : 5 * a * A ^ 2 = 6 * B) :
    kumarMukamelValue 0 (a ^ 3 * A) (a * t) = a ^ 6 * freyValue A B t := by
  dsimp [kumarMukamelValue, freyValue]
  linear_combination 2 * a ^ 6 * t * parameter

theorem correspondence_scale (A a r s v z : R) :
    kumarMukamelCorrespondence 0 (a ^ 3 * A) r (a * s) (a ^ 3 * v) (a * z) =
      2 * a ^ 4 * correspondence A r s v z := by
  dsimp [kumarMukamelCorrespondence, correspondence]
  ring

/-- The denominator obtained from the two prescribed differential eigenvalues. -/
def ordinateDenominator (A r s v z : R) : R :=
  v + (2 * r - 1) * s ^ 3 - r * A + (1 - r) * s ^ 2 * z

/-- An explicit numerator for the second point of the correspondence. -/
def ordinateNumerator (A B r s v z : R) : R :=
  -v * (8 * s * z ^ 2 + 3 * (r - 3) * s ^ 2 * z +
    (r - 1) * v + 4 * (r - 1) * s ^ 3 + (3 * r + 5) * A) +
    (3 * s ^ 5 + 15 * A * s ^ 2 + 6 * B) * ((r + 1) * z - (r - 1) * s)

private def relationMultiplier (A B r s v z : R) : R :=
    (5 * r + 25) * A ^ 3 +
    (5 * r + 5) * A ^ 2 * v +
    (80 * r - 10) * A ^ 2 * s ^ 3 +
    (50 * r - 170) * A ^ 2 * s ^ 2 * z +
    (10 * r - 20) * A ^ 2 * s * z ^ 2 +
    (27 * r + 45) * A * B * s +
    (-3 * r - 15) * A * B * z +
    (45 * r - 65) * A * s ^ 3 * v +
    (-6 * r - 50) * A * s ^ 2 * z * v +
    (16 * r - 10) * A * s * z ^ 2 * v +
    (131 * r - 175) * A * s ^ 6 +
    (91 * r - 355) * A * s ^ 5 * z +
    (-21 * r + 235) * A * s ^ 4 * z ^ 2 +
    (18 * r - 60) * A * s ^ 3 * z ^ 3 +
    (2 * r) * A * s ^ 2 * z ^ 4 +
    (r - 5) * A * s * z ^ 5 +
    (27 * r - 27) * B * s * v +
    (-3 * r - 3) * B * z * v +
    (117 * r - 117) * B * s ^ 4 +
    (129 * r - 387) * B * s ^ 3 * z +
    (84) * B * s ^ 2 * z ^ 2 +
    (16 * r - 16) * s ^ 6 * v +
    (-9 * r - 7) * s ^ 5 * z * v +
    (r - 5) * s ^ 4 * z ^ 2 * v +
    (-4 * r - 2) * s ^ 3 * z ^ 3 * v +
    (2 * r - 4) * s ^ 2 * z ^ 4 * v +
    (r - 1) * s * z ^ 5 * v +
    (16 * r - 16) * s ^ 9 +
    (9 * r - 25) * s ^ 8 * z +
    (r + 7) * s ^ 7 * z ^ 2 +
    (-2 * r) * s ^ 6 * z ^ 3 +
    (-10) * s ^ 5 * z ^ 4 +
    (-3 * r + 15) * s ^ 4 * z ^ 5 +
    (2 * r - 6) * s ^ 3 * z ^ 6

private def curveMultiplier (A B r s v z : R) : R :=
    (20 * r + 60) * A ^ 2 * s +
    (10 * r + 30) * A ^ 2 * z +
    (4 * r + 20) * A * s * v +
    (46 * r + 30) * A * s ^ 4 +
    (20) * A * s ^ 3 * z +
    (18 * r - 90) * A * s ^ 2 * z ^ 2 +
    (6 * r + 30) * A * s * z ^ 3 +
    (6 * r - 18) * B * s ^ 2 +
    (24) * B * s * z +
    (-6 * r - 18) * B * z ^ 2 +
    (-2 * r + 6) * s * v ^ 2 +
    (-16 * r + 48) * s ^ 4 * v +
    (-24 * r + 48) * s ^ 3 * z * v +
    (16 * r - 16) * s ^ 2 * z ^ 2 * v +
    (-14 * r + 42) * s ^ 7 +
    (-98 * r + 270) * s ^ 6 * z +
    (42 * r - 126) * s ^ 4 * z ^ 3 +
    (28) * s ^ 3 * z ^ 4

/-- The coefficient of the square of the square-root parameter in the certificate. -/
private def rootMultiplier (A B s v z : R) : R :=
  s * ((-v * (3 * s ^ 2 * z + v + 4 * s ^ 3 + 3 * A) +
    (3 * s ^ 5 + 15 * A * s ^ 2 + 6 * B) * (z - s)) ^ 2 -
    4 * (2 * s ^ 3 - A - s ^ 2 * z) ^ 2 * freyValue A B z) -
  (relationMultiplier A B 1 s v z - relationMultiplier A B 0 s v z) *
    ((-v + s ^ 3 + A) * z + s * v + s ^ 4 + 3 * A * s)

/-- An exact integral polynomial certificate for the second projection. -/
private theorem ordinate_polynomial_certificate (A B r s v z : R) :
    s * ((ordinateNumerator A B r s v z) ^ 2 -
      4 * (ordinateDenominator A r s v z) ^ 2 * freyValue A B z) =
    relationMultiplier A B r s v z * correspondence A r s v z +
    curveMultiplier A B r s v z * (v ^ 2 - freyValue A B s) +
    rootMultiplier A B s v z * (r ^ 2 - 5) := by
  dsimp [ordinateNumerator, ordinateDenominator, freyValue,
    relationMultiplier, curveMultiplier, rootMultiplier, correspondence]
  ring

theorem ordinate_numerator_square [IsDomain R] (A B r s v z : R)
    (square_root : r ^ 2 = 5)
    (point : v ^ 2 = freyValue A B s)
    (relation : correspondence A r s v z = 0)
    (abscissa_nonzero : s ≠ 0) :
    (ordinateNumerator A B r s v z) ^ 2 =
      4 * (ordinateDenominator A r s v z) ^ 2 * freyValue A B z := by
  have zero :
      s * ((ordinateNumerator A B r s v z) ^ 2 -
        4 * (ordinateDenominator A r s v z) ^ 2 * freyValue A B z) = 0 := by
    simpa only [relation, point, square_root, sub_self, mul_zero, add_zero] using
      ordinate_polynomial_certificate A B r s v z
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left abscissa_nonzero)

end PolynomialIdentities

section FieldIdentities
variable {K L : Type*} [Field K] [Field L]

def secondOrdinate (A B r s v z : K) : K :=
  ordinateNumerator A B r s v z / (2 * ordinateDenominator A r s v z)

theorem second_ordinate_on_curve (A B r s v z : K)
    (two : (2 : K) ≠ 0)
    (square_root : r ^ 2 = 5)
    (point : v ^ 2 = freyValue A B s)
    (relation : correspondence A r s v z = 0)
    (abscissa_nonzero : s ≠ 0)
    (denominator_nonzero : ordinateDenominator A r s v z ≠ 0) :
    (secondOrdinate A B r s v z) ^ 2 = freyValue A B z := by
  rw [secondOrdinate, div_pow]
  apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero two denominator_nonzero))).2
  calc
    (ordinateNumerator A B r s v z) ^ 2 =
        4 * (ordinateDenominator A r s v z) ^ 2 * freyValue A B z :=
      ordinate_numerator_square A B r s v z square_root point relation abscissa_nonzero
    _ = freyValue A B z * (2 * ordinateDenominator A r s v z) ^ 2 := by ring

theorem second_ordinate_naturality (f : K →+* L) (A B r s v z : K) :
    f (secondOrdinate A B r s v z) =
      secondOrdinate (f A) (f B) (f r) (f s) (f v) (f z) := by
  simp [secondOrdinate, ordinateNumerator, ordinateDenominator, map_ofNat]

end FieldIdentities

#print axioms frey_scale_to_kumar_mukamel
#print axioms correspondence_scale
#print axioms ordinate_numerator_square
#print axioms second_ordinate_on_curve
#print axioms second_ordinate_naturality

end BealCM.RealCorrespondence
