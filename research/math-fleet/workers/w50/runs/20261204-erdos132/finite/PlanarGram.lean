module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring

public section
namespace Erdos132.PlanarGram

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Squared Euclidean distance. -/
@[expose] noncomputable def sqDist (x y : Plane) : ℝ := dist x y ^ 2

theorem sqDist_pos {x y : Plane} (h : x ≠ y) : 0 < sqDist x y :=
  pow_pos (dist_pos.mpr h) _

theorem sqDist_coords (x y : Plane) :
    sqDist x y = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  simp [sqDist, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The determinant of twice the Gram matrix with point 0 as origin, in
lexicographic order on the six unordered pairs of four points. -/
@[expose] def gramPolynomial (s01 s02 s03 s12 s13 s23 : ℝ) : ℝ :=
  let a := 2*s01
  let b := 2*s02
  let c := 2*s03
  let u := s01+s02-s12
  let v := s01+s03-s13
  let w := s02+s03-s23
  a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2

/-- Three vectors in the Euclidean plane have vanishing Gram determinant. -/
theorem gram_eq_zero (p₀ p₁ p₂ p₃ : Plane) :
    gramPolynomial (sqDist p₀ p₁) (sqDist p₀ p₂) (sqDist p₀ p₃)
      (sqDist p₁ p₂) (sqDist p₁ p₃) (sqDist p₂ p₃) = 0 := by
  simp only [gramPolynomial, sqDist_coords]
  ring

end Erdos132.PlanarGram

#print axioms Erdos132.PlanarGram.sqDist_pos
#print axioms Erdos132.PlanarGram.sqDist_coords
#print axioms Erdos132.PlanarGram.gram_eq_zero
