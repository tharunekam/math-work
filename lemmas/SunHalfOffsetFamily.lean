module

prelude
public import Init.Data.Nat.Div.Basic
import Init.Data.Int.Linear
import Init.RCases
import Init.ByCases
import Init.Grind.Util
import Init.Grind.Tactics
import Init.Grind.Ring.CommSemiringAdapter
import Init.Grind.Ring.CommSolver
import Init.GrindInstances.Ring.Nat

public section

/-! Closed witness formulas for a family of inputs in the fixed-input problem. -/
namespace SunHalfOffsetFamily

private theorem oddPow (v m : Nat) : ∃ t, (2*v+1)^m = 2*t+1 := by
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨2*t*v+t+v,by rw [Nat.pow_succ,ht]; grind⟩

private theorem completeSquare (u v w : Nat)
    (hw : w^2 + 2*v*(3*u+1) = v^2+(3*u+1)^2) :
    7*(2*u^2+2*u+2*v^2+2*v+1) = (2*u+1)^2+(2*v+1)^2+(u+3*v+2)^2+w^2 := by
  let L := 7*(2*u^2+2*u+2*v^2+2*v+1)
  let R := (2*u+1)^2+(2*v+1)^2+(u+3*v+2)^2
  let z := 2*v*(3*u+1)
  have h : L+z = R+(v^2+(3*u+1)^2) := by
    dsimp [L,R,z]
    clear hw
    grind only
  rw [←hw] at h
  have h' : L+z = (R+w^2)+z := h.trans (Nat.add_assoc R (w^2) z).symm
  exact Nat.add_right_cancel h'

/-- The free roots are (r+3s)/2 and |3r−s|/2, with r and s odd. -/
theorem odd_pair (r s : Nat) (hr : ∃ t, r=2*t+1) (hs : ∃ t, s=2*t+1) :
    ∃ x y : Nat, 7*((r^2+s^2)/2)=r^2+s^2+x^2+y^2 := by
  obtain ⟨u,rfl⟩ := hr
  obtain ⟨v,rfl⟩ := hs
  have he : ((2*u+1)^2+(2*v+1)^2)/2=2*u^2+2*u+2*v^2+2*v+1 := by
    have : (2*u+1)^2+(2*v+1)^2 = 2*(2*u^2+2*u+2*v^2+2*v+1) := by grind
    rw [this,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [he]
  let t := 3*u+1
  by_cases h : v ≤ t
  · obtain ⟨w,hw⟩ := Nat.le.dest h
    dsimp [t] at hw
    refine ⟨u+3*v+2,w,completeSquare u v w ?_⟩
    rw [←hw]
    clear he h hw
    grind only
  · obtain ⟨w,hw⟩ := Nat.le.dest (Nat.le_of_not_ge h)
    dsimp [t] at hw
    refine ⟨u+3*v+2,w,completeSquare u v w ?_⟩
    rw [←hw]
    clear he h hw
    grind only

/-- Both odd restricted exponents vary freely. This constructs an exact representation
at each input, using the prescribed roots 3^b and 5^d. -/
theorem explicit_family (b d : Nat) :
    ∃ x y : Nat, 7*(((3^b)^2+(5^d)^2)/2)=(3^b)^2+(5^d)^2+x^2+y^2 :=
  odd_pair (3^b) (5^d) (oddPow 1 b) (oddPow 2 d)

end SunHalfOffsetFamily
