import ProjectiveSimilarity
import IntegralAnchorReal
import PlanarGram
import Mathlib.Tactic.LinearCombination

namespace Erdos132.ProjectiveSimilarity

open Erdos132.IntegralAnchor (Coeff value scale value_scale)
open Erdos132.PlanarGram (Plane sqDist)

/-- A certificate compares integer coefficient pairs before evaluating the
quadratic generator. The relative squared lengths determine the whole indexed
shape in every real specialization in which the distinct sites exist. -/
theorem of_integer_coefficients (p q : Fin 13 ↪ Plane) (β s : ℝ)
    (C : Fin 13 → Fin 13 → Coeff) (D : Fin 13 → Fin 13 → ℤ)
    (input : ∀ i j : Fin 13,i<j → sqDist (p i) (p j)=s*value β (C i j))
    (model : ∀ i j : Fin 13,i<j → sqDist (q i) (q j)=(D i j : ℝ))
    (witness : ∀ i j : Fin 13,i<j → scale (D 0 1) (C i j)=scale (D i j) (C 0 1)) :
    Similar p q := by
  have upper (i j : Fin 13) (ij : i<j) :
      sqDist (p i) (p j)*sqDist (q 0) (q 1)=sqDist (q i) (q j)*sqDist (p 0) (p 1) := by
    have eq := congrArg (value β) (witness i j ij)
    simp only [value_scale] at eq
    rw [input i j ij,input 0 1 (by decide),model i j ij,model 0 1 (by decide)]
    linear_combination s*eq
  apply similar p q (1 : Fin 13) 0 (p.injective.ne (by decide)) (q.injective.ne (by decide))
  intro i j
  rcases lt_trichotomy i j with ij | same | ji
  · exact upper i j ij
  · subst j
    simp
  · simpa only [sqDist,dist_comm (p j) (p i),dist_comm (q j) (q i)]
      using upper j i ji

end Erdos132.ProjectiveSimilarity
#print axioms Erdos132.ProjectiveSimilarity.of_integer_coefficients
