import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Independent algebra audit of the descent identities in the research note
joint-classification.md.  This file proves generic identities and a local
implication only.  It does not prove the joint classification, overlap freedom,
any finite base calculation, or Shallit's scalar Hankel conjecture.

Coordinate 0 here is letter 1 in the research note.
-/

namespace ShallitDescentAudit

abbrev Profile := Fin 4 → ℚ

def evenMap (v : Profile) : Profile :=
  ![v 0 + v 2, v 1, v 3, 0]

def oddMap (v : Profile) : Profile :=
  ![0, v 0 + v 3, v 1, v 2]

def yEven (u v : ℕ → Profile) (t : ℕ) : Profile :=
  evenMap (u t) + oddMap (v t)

def yOdd (u v : ℕ → Profile) (t : ℕ) : Profile :=
  oddMap (u t) + evenMap (v (t + 1))

theorem first_coordinate_identity (u v : ℕ → Profile) (t : ℕ) :
    u t 0 = yEven u v t 0 - yOdd u v t 3 := by
  simp [yEven, yOdd, evenMap, oddMap]

theorem third_coordinate_identity (u v : ℕ → Profile) (t : ℕ) :
    u t 2 = yOdd u v t 3 := by
  simp [yOdd, evenMap, oddMap]

theorem second_difference_identity (u v : ℕ → Profile) (t : ℕ) :
    u (t + 1) 1 - u t 1 =
      (yEven u v (t + 1) 1 + yEven u v (t + 1) 3) -
        yOdd u v t 0 - yOdd u v t 2 := by
  simp [yEven, yOdd, evenMap, oddMap]
  ring

theorem fourth_difference_identity (u v : ℕ → Profile) (t : ℕ) :
    u (t + 1) 3 - u t 3 =
      yEven u v t 0 + yEven u v (t + 1) 2 -
        yOdd u v t 1 - yOdd u v t 3 := by
  simp [yEven, yOdd, evenMap, oddMap]
  ring

/-- Vanishing at two consecutive complete parent rows makes the even part constant. -/
theorem two_parent_rows (u v : ℕ → Profile) (t : ℕ)
    (he0 : yEven u v t = 0) (ho0 : yOdd u v t = 0)
    (he1 : yEven u v (t + 1) = 0) (ho1 : yOdd u v (t + 1) = 0) :
    u (t + 1) = u t := by
  ext i
  fin_cases i
  · rw [first_coordinate_identity u v (t + 1), first_coordinate_identity u v t]
    simp [he0, ho0, he1, ho1]
  · have h := second_difference_identity u v t
    simp only [he1, ho0, Pi.zero_apply, add_zero, sub_zero] at h
    exact sub_eq_zero.mp h
  · rw [third_coordinate_identity u v (t + 1), third_coordinate_identity u v t]
    simp [ho0, ho1]
  · have h := fourth_difference_identity u v t
    simp only [he0, he1, ho0, Pi.zero_apply, add_zero, sub_zero] at h
    exact sub_eq_zero.mp h

end ShallitDescentAudit

#print axioms ShallitDescentAudit.first_coordinate_identity
#print axioms ShallitDescentAudit.third_coordinate_identity
#print axioms ShallitDescentAudit.second_difference_identity
#print axioms ShallitDescentAudit.fourth_difference_identity
#print axioms ShallitDescentAudit.two_parent_rows
