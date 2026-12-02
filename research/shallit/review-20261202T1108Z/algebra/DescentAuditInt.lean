import Std.Tactic

/-!
Independent kernel audit of the integer form of the four descent identities.
Every rational finite kernel can be scaled to integer coefficients, but that
scaling bridge is not claimed as a theorem in this file.  This proves only
generic algebra and a local two-row implication, not the Hankel conjecture.

Coordinate 0 corresponds to letter 1 in joint-classification.md.
-/

namespace ShallitIntegerDescentAudit

abbrev Profile := Fin 4 → Int

def evenMap (v : Profile) (i : Fin 4) : Int :=
  if i = 0 then v 0 + v 2 else if i = 1 then v 1 else if i = 2 then v 3 else 0

def oddMap (v : Profile) (i : Fin 4) : Int :=
  if i = 0 then 0 else if i = 1 then v 0 + v 3 else if i = 2 then v 1 else v 2

def yEven (u v : Nat → Profile) (t : Nat) (i : Fin 4) : Int :=
  evenMap (u t) i + oddMap (v t) i

def yOdd (u v : Nat → Profile) (t : Nat) (i : Fin 4) : Int :=
  oddMap (u t) i + evenMap (v (t + 1)) i

theorem first_coordinate_identity (u v : Nat → Profile) (t : Nat) :
    u t 0 = yEven u v t 0 - yOdd u v t 3 := by
  simp [yEven, yOdd, evenMap, oddMap] <;> omega

theorem third_coordinate_identity (u v : Nat → Profile) (t : Nat) :
    u t 2 = yOdd u v t 3 := by
  simp [yOdd, evenMap, oddMap]

theorem second_difference_identity (u v : Nat → Profile) (t : Nat) :
    u (t + 1) 1 - u t 1 =
      (yEven u v (t + 1) 1 + yEven u v (t + 1) 3) -
        yOdd u v t 0 - yOdd u v t 2 := by
  simp [yEven, yOdd, evenMap, oddMap] <;> omega

theorem fourth_difference_identity (u v : Nat → Profile) (t : Nat) :
    u (t + 1) 3 - u t 3 =
      yEven u v t 0 + yEven u v (t + 1) 2 -
        yOdd u v t 1 - yOdd u v t 3 := by
  simp [yEven, yOdd, evenMap, oddMap] <;> omega

/-- Zero output on two consecutive complete parent rows forces equal even parts. -/
theorem two_parent_rows (u v : Nat → Profile) (t : Nat)
    (he0 : ∀ i, yEven u v t i = 0) (ho0 : ∀ i, yOdd u v t i = 0)
    (he1 : ∀ i, yEven u v (t + 1) i = 0) (ho1 : ∀ i, yOdd u v (t + 1) i = 0) :
    u (t + 1) = u t := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · have h0 := first_coordinate_identity u v t
    have h1 := first_coordinate_identity u v (t + 1)
    simp only [he0, ho0, he1, ho1] at h0 h1
    omega
  · have h := second_difference_identity u v t
    simp only [he1, ho0] at h
    omega
  · have h0 := third_coordinate_identity u v t
    have h1 := third_coordinate_identity u v (t + 1)
    simp only [ho0, ho1] at h0 h1
    omega
  · have h := fourth_difference_identity u v t
    simp only [he0, he1, ho0] at h
    omega

end ShallitIntegerDescentAudit

#print axioms ShallitIntegerDescentAudit.first_coordinate_identity
#print axioms ShallitIntegerDescentAudit.third_coordinate_identity
#print axioms ShallitIntegerDescentAudit.second_difference_identity
#print axioms ShallitIntegerDescentAudit.fourth_difference_identity
#print axioms ShallitIntegerDescentAudit.two_parent_rows
