prelude
import BinaryBlueSurplus
import BinarySwitchFrequency

namespace Erdos77BinarySwitch
open Erdos77Binary

/-- Third vertices different from the two fixed pins that realize the upper full-cube
all-blue common-neighbor count. The pins and third vertex may include the cube origin. -/
def upperChoices (t : Nat) (u v w : Cube (dim t)) : Prop :=
  w≠u ∧ w≠v ∧ 8*mass (dim t) (fullBlue t u v w) = (2:Int)^(dim t)+4*(2:Int)^t

/-- For any two fixed distinct cube vertices, exactly q/2−2 of the q−2 remaining
third vertices attain the upper all-blue count; the other q/2 attain the lower count. -/
theorem upper_choices_exact (t : Nat) (u v : Cube (dim t)) (huv : u≠v) :
    2 * mass (dim t) (upperChoices t u v) + 4 = (2:Int)^(dim t) := by
  let n:=dim t
  let P (w : Cube n) := corr t u v w=(2:Int)^t
  let P1 (w : Cube n) := P w ∧ w≠u
  let P2 (w : Cube n) := P1 w ∧ w≠v
  obtain ⟨pu,pv⟩ := repeated_positive t u v
  have del1 : mass n P=mass n P1+1 := mass_delete_member n P u pu
  have del2 : mass n P1=mass n P2+1 := mass_delete_member n P1 v ⟨pv,Ne.symm huv⟩
  have eq : P2=upperChoices t u v := by
    funext w
    apply propext
    constructor
    · rintro ⟨⟨hc,hwu⟩,hwv⟩
      have e:=blue_by_correlation t u v w huv (Ne.symm hwu) (Ne.symm hwv)
      change corr t u v w=(2:Int)^t at hc
      change 8 * mass n (fullBlue t u v w)=(2:Int)^n+3*(2:Int)^t+corr t u v w at e
      refine ⟨hwu,hwv,?_⟩
      dsimp only [n] at e
      omega
    · rintro ⟨hwu,hwv,high⟩
      have e:=blue_by_correlation t u v w huv (Ne.symm hwu) (Ne.symm hwv)
      change 8 * mass n (fullBlue t u v w)=(2:Int)^n+3*(2:Int)^t+corr t u v w at e
      refine ⟨⟨?_,hwu⟩,hwv⟩
      change corr t u v w=(2:Int)^t
      dsimp only [n] at e
      omega
  rw [←eq]
  have half : 2*mass n P=(2:Int)^n := half_positive t u v huv
  change 2*mass n P2+4=(2:Int)^n
  omega

end Erdos77BinarySwitch

#print axioms Erdos77BinarySwitch.upper_choices_exact
