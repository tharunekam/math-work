import Init
open Lean.Grind Std
universe u
/-! The homogeneous half-angle coordinates certify that distinct positive labels in the
split nodal normalization have nonparallel physical normals. -/

namespace SplitNodalHalfAngle

theorem halfAngleDeterminant {R : Type u} [CommRing R] (s a b : R) :
    (1 - s ^ 4 * a) * (s * (s ^ 2 + b)) -
        (1 - s ^ 4 * b) * (s * (s ^ 2 + a)) =
      s * (1 + s ^ 6) * (b - a) := by
  grind

theorem halfAngleDot {R : Type u} [CommRing R] (s a b : R) :
    s * (s ^ 2 + a) * (s * (s ^ 2 + b)) +
        (1 - s ^ 4 * a) * (1 - s ^ 4 * b) =
      (1 + s ^ 6) * (1 + s ^ 2 * a * b) := by
  grind

theorem normalDeterminant {R : Type u} [CommRing R] (u k v l : R) :
    (4 * u ^ 2 * k) * (2 * v * (v ^ 2 - l ^ 2)) -
        (2 * u * (u ^ 2 - k ^ 2)) * (4 * v ^ 2 * l) =
      8 * u * v * (k * v - l * u) * (u * v + k * l) := by
  grind

theorem positiveNormalDeterminant {R : Type u} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (s a b : R)
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) :
    let u := s * (s ^ 2 + a)
    let v := s * (s ^ 2 + b)
    let k := 1 - s ^ 4 * a
    let l := 1 - s ^ 4 * b
    0 < (4 * u ^ 2 * k) * (2 * v * (v ^ 2 - l ^ 2)) -
      (2 * u * (u ^ 2 - k ^ 2)) * (4 * v ^ 2 * l) := by
  have addPos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by
    simpa only [AddCommMonoid.zero_add] using OrderedAdd.add_lt_add hx hy
  have h1 : (0 : R) < 1 := OrderedRing.zero_lt_one
  have h8 : (0 : R) < 8 := by
    rw [show (8 : R) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by grind]
    repeat first | assumption | apply addPos
  have h2 : 0 < s ^ 2 := by
    rw [show s ^ 2 = s * s by grind]
    exact OrderedRing.mul_pos hs hs
  have h6 : 0 < s ^ 6 := by
    rw [show s ^ 6 = s ^ 2 * s ^ 2 * s ^ 2 by grind]
    exact OrderedRing.mul_pos (OrderedRing.mul_pos h2 h2) h2
  have hb : 0 < b := Std.lt_trans ha hab
  have hba : 0 < b - a := OrderedAdd.sub_pos_iff.mpr hab
  dsimp only
  rw [normalDeterminant, halfAngleDeterminant, halfAngleDot]
  repeat first | assumption | apply OrderedRing.mul_pos | apply addPos

theorem supportPolynomial {R : Type u} [CommRing R] (t S x y : R) :
    4 * t * x + 2 * (1 - t ^ 2) * y - (t * (1 - t ^ 2) + S * (1 + t ^ 2)) =
      t ^ 3 - (2 * y + S) * t ^ 2 + (4 * x - 1) * t + (2 * y - S) := by
  grind

end SplitNodalHalfAngle

#print axioms SplitNodalHalfAngle.halfAngleDeterminant
#print axioms SplitNodalHalfAngle.halfAngleDot
#print axioms SplitNodalHalfAngle.normalDeterminant
#print axioms SplitNodalHalfAngle.supportPolynomial

#print axioms SplitNodalHalfAngle.positiveNormalDeterminant
