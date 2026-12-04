import TwoPattern
import Mathlib.Tactic.FinCases

namespace Erdos132.Seven

open Erdos132.FiveColors Erdos132.PlanarGram

/-- The four sides have squared length s, and the two diagonals 2s.
Vertices in this predicate are numbered 00,10,01,11. -/
def squareLabels (p : Fin 4 → Plane) (s : ℝ) : Prop :=
  sqDist (p 0) (p 1) = s ∧ sqDist (p 0) (p 2) = s ∧
  sqDist (p 1) (p 3) = s ∧ sqDist (p 2) (p 3) = s ∧
  sqDist (p 0) (p 3) = 2*s ∧ sqDist (p 1) (p 2) = 2*s

/-- Given arbitrary labels, identify the long perfect matching and reorder
the points into canonical square order by one of two transpositions or
the identity. Symmetry of the input Boolean labels is unnecessary. -/
theorem reindex_ratio_two (p : Fin 4 → Plane) (lab : Fin 4 → Fin 4 → Bool)
    {s : ℝ} (hs : 0 < s)
    (labels : ∀ i j, i ≠ j → sqDist (p i) (p j) = s * weight (lab i j) 2) :
    ∃ σ : Equiv.Perm (Fin 4), squareLabels (p ∘ σ) s := by
  have h := two_anchor_long_matching p lab hs labels
  have ab := labels 0 1 (by decide)
  have ac := labels 0 2 (by decide)
  have ad := labels 0 3 (by decide)
  have bc := labels 1 2 (by decide)
  have bd := labels 1 3 (by decide)
  have cd := labels 2 3 (by decide)
  have sym (i j : Fin 4) : sqDist (p j) (p i) = sqDist (p i) (p j) := by
    simp only [sqDist, dist_comm (p j) (p i)]
  rcases h with ⟨fa,ff,fb,fc,fd,fe⟩ | ⟨fb,fe,fa,fc,fd,ff⟩ | ⟨fc,fd,fa,fb,fe,ff⟩
  · refine ⟨Equiv.swap 1 3, ?_⟩
    simp only [fa,fb,fc,fd,fe,ff,weight,ite_true,ite_false,mul_one,Bool.false_eq_true,
      mul_comm s 2] at ab ac ad bc bd cd
    change sqDist (p 0) (p 3) = s ∧ sqDist (p 0) (p 2) = s ∧
      sqDist (p 3) (p 1) = s ∧ sqDist (p 2) (p 1) = s ∧
      sqDist (p 0) (p 1) = 2*s ∧ sqDist (p 3) (p 2) = 2*s
    exact ⟨ad, ac, (sym 1 3).trans bd, (sym 1 2).trans bc, ab, (sym 2 3).trans cd⟩
  · refine ⟨Equiv.swap 2 3, ?_⟩
    simp only [fa,fb,fc,fd,fe,ff,weight,ite_true,ite_false,mul_one,Bool.false_eq_true,
      mul_comm s 2] at ab ac ad bc bd cd
    change sqDist (p 0) (p 1) = s ∧ sqDist (p 0) (p 3) = s ∧
      sqDist (p 1) (p 2) = s ∧ sqDist (p 3) (p 2) = s ∧
      sqDist (p 0) (p 2) = 2*s ∧ sqDist (p 1) (p 3) = 2*s
    exact ⟨ab, ad, bc, (sym 2 3).trans cd, ac, bd⟩
  · refine ⟨Equiv.refl _, ?_⟩
    simp only [fa,fb,fc,fd,fe,ff,weight,ite_true,ite_false,mul_one,Bool.false_eq_true,
      mul_comm s 2] at ab ac ad bc bd cd
    exact ⟨ab, ac, bd, cd, ad, bc⟩

end Erdos132.Seven

#print axioms Erdos132.Seven.reindex_ratio_two
