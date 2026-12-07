import Mathlib

namespace Fleet661

def tripleDet (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

def triplePolynomial (u v w x : ℤ × ℤ) : ℤ :=
  tripleDet u v * tripleDet x u * tripleDet x v +
  tripleDet v w * tripleDet x v * tripleDet x w +
  tripleDet w u * tripleDet x w * tripleDet x u

theorem triple_poly_at_first (u v w : ℤ × ℤ) :
    triplePolynomial u v w u =
      -(tripleDet v w * tripleDet w u * tripleDet u v) := by
  unfold triplePolynomial tripleDet
  ring

theorem triple_poly_at_second (u v w : ℤ × ℤ) :
    triplePolynomial u v w v =
      -(tripleDet v w * tripleDet w u * tripleDet u v) := by
  unfold triplePolynomial tripleDet
  ring

theorem triple_poly_at_third (u v w : ℤ × ℤ) :
    triplePolynomial u v w w =
      -(tripleDet v w * tripleDet w u * tripleDet u v) := by
  unfold triplePolynomial tripleDet
  ring

theorem triple_det_relation_first (u v w : ℤ × ℤ) :
    tripleDet v w * u.1 + tripleDet w u * v.1 + tripleDet u v * w.1 = 0 := by
  unfold tripleDet
  ring

theorem triple_det_relation_second (u v w : ℤ × ℤ) :
    tripleDet v w * u.2 + tripleDet w u * v.2 + tripleDet u v * w.2 = 0 := by
  unfold tripleDet
  ring

theorem triple_heron_factor (a b c : ℤ) :
    4 * a^2 * b^2 - (c^2 - a^2 - b^2)^2 =
      ((a+b)^2-c^2) * (c^2-(a-b)^2) := by
  ring

def tripleMaskA (r t : ℤ) : Fin 4 → ℤ × ℤ :=
  ![(0,0), (0,2*t), (-r-t,-r-t), (-r-t,-r+t)]

def tripleMaskB (r t : ℤ) : Fin 4 → ℤ × ℤ :=
  ![(-r,t), (-t,-r), (t,-r), (-r-2*t,t)]

def tripleSq (p q : ℤ × ℤ) : ℤ :=
  (p.1-q.1)^2 + (p.2-q.2)^2

theorem triple_mask_palette (r t : ℤ) (i j : Fin 4) :
    tripleSq (tripleMaskA r t i) (tripleMaskB r t j) =
       r^2+t^2 ∨
    tripleSq (tripleMaskA r t i) (tripleMaskB r t j) =
       (r+2*t)^2+t^2 := by
  fin_cases i <;> fin_cases j <;>
    simp [tripleSq, tripleMaskA, tripleMaskB] <;>
    first | left; ring | right; ring

theorem triple_mask_gap (r t : ℤ) :
    ((r+2*t)^2+t^2)-(r^2+t^2) = 4*t*(r+t) := by
  ring

end Fleet661
