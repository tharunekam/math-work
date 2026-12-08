import Mathlib

namespace Erdos132.EquilateralSpokes

def normSq (x y : ℝ) := x^2 + x*y + y^2

def level (a b c : ℝ) :=
  (a-b)^2 + (a-c)^2 + (b-c)^2 - 6*(a+b+c-3)

/-- The equilateral triangle with triangular coordinates (1,0), (-1,1)
and (0,-1) imposes this symmetric identity on the three squared spokes. -/
theorem equilateral_level (x y : ℝ) :
    level (1 + normSq x y - (2*x+y)) (1 + normSq x y + x-y)
      (1 + normSq x y + x+2*y) = 0 := by
  unfold level normSq
  ring

theorem spoke_sum (x y : ℝ) :
    (1 + normSq x y - (2*x+y)) + (1 + normSq x y + x-y) +
      (1 + normSq x y + x+2*y) = 3*(1 + normSq x y) := by ring

theorem changing_one_square {x y z w : ℝ} (different : z ≠ w)
    (first : level x y z = 0) (second : level x y w = 0) :
    z+w = x+y+3 := by
  have prod : (z-w)*(z+w-x-y-3) = 0 := by
    unfold level at first second
    linear_combination (first-second)/2
  have e := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr different)
  linarith

/-- Three distinct three-element subsets of a four-element palette cannot
all be equilateral spoke triples. The common entry is a. -/
theorem no_three_triples {a b c d : ℝ} (hcd : c ≠ d)
    (hbd : b ≠ d) (hbc : b ≠ c)
    (abc : level a b c = 0) (abd : level a b d = 0)
    (acd : level a c d = 0) : False := by
  have acb : level a c b = 0 := by
    unfold level at abc ⊢
    linear_combination abc
  have h₁ := changing_one_square hcd abc abd
  have h₂ := changing_one_square hbd acb acd
  apply hbc
  linarith

/-- Triangles on the same circle and with the same center give equal
two-element residual multisets when one squared spoke matches. -/
theorem residual_pair {a b c d : ℝ} (hs : a+b=c+d)
    (hq : a^2+b^2=c^2+d^2) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hb : b = c+d-a := by linarith
  rw [hb] at hq
  have e : (a-c)*(a-d)=0 := by nlinarith only [hq]
  rcases mul_eq_zero.mp e with e | e
  · left; constructor <;> linarith
  · right; constructor <;> linarith

#print axioms no_three_triples

end Erdos132.EquilateralSpokes
