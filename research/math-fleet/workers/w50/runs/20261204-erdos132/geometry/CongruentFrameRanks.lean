import Mathlib

namespace Erdos132.CongruentFrameRanks

def norm2 (x y : ℝ) : ℝ := x^2+y^2
def proj (u v x y : ℝ) : ℝ := u*x+v*y
def side (u v x y : ℝ) : ℝ := u*y-v*x

theorem frame_identity (u v x y : ℝ) :
    (proj u v x y)^2+(side u v x y)^2=norm2 u v*norm2 x y := by
  unfold norm2 proj side
  ring

theorem equal_two_pin_projection {u v U V x y X Y : ℝ}
    (base : norm2 u v=norm2 U V) (first : norm2 x y=norm2 X Y)
    (second : norm2 (x-u) (y-v)=norm2 (X-U) (Y-V)) :
    proj u v x y=proj U V X Y := by
  unfold norm2 at base first second
  unfold proj
  linear_combination (first+base-second)/2

theorem equal_oriented_side {u v U V x y X Y : ℝ}
    (base : norm2 u v=norm2 U V) (first : norm2 x y=norm2 X Y)
    (second : norm2 (x-u) (y-v)=norm2 (X-U) (Y-V))
    (orientation : 0≤side u v x y*side U V X Y) :
    side u v x y=side U V X Y := by
  have a := frame_identity u v x y
  have b := frame_identity U V X Y
  rw [base,first,equal_two_pin_projection base first second] at a
  have factor : (side u v x y-side U V X Y)*(side u v x y+side U V X Y)=0 := by
    linear_combination a-b
  rcases mul_eq_zero.mp factor with h|h
  · exact sub_eq_zero.mp h
  · nlinarith only [h,orientation,sq_nonneg (side u v x y),sq_nonneg (side U V X Y),
      congrArg (fun t : ℝ => t^2) h]

/-- Matching oriented frame coordinates preserve every new squared edge. -/
theorem transfer_edge {u v U V x y z t X Y Z T ε : ℝ}
    (base : norm2 u v=norm2 U V) (nonzero : norm2 U V≠0) (sign : ε^2=1)
    (xp : proj u v x y=proj U V X Y) (zp : proj u v z t=proj U V Z T)
    (xs : side u v x y=ε*side U V X Y) (zs : side u v z t=ε*side U V Z T) :
    norm2 (x-z) (y-t)=norm2 (X-Z) (Y-T) := by
  have expandP (a b c d e f : ℝ) : proj a b (c-e) (d-f)=proj a b c d-proj a b e f := by
    unfold proj; ring
  have expandS (a b c d e f : ℝ) : side a b (c-e) (d-f)=side a b c d-side a b e f := by
    unfold side; ring
  have h := frame_identity u v (x-z) (y-t)
  have h' := frame_identity U V (X-Z) (Y-T)
  rw [expandP,expandS,xp,zp,xs,zs,base] at h
  rw [expandP,expandS] at h'
  have zero : norm2 U V*(norm2 (x-z) (y-t)-norm2 (X-Z) (Y-T))=0 := by
    linear_combination h'-h+(side U V X Y-side U V Z T)^2*sign
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nonzero)

theorem rotation_preserves_radius {c s a b p q x y : ℝ}
    (unit : c^2+s^2=1) (ox : c*p-s*q+a=p) (oy : s*p+c*q+b=q) :
    norm2 (c*x-s*y+a-p) (s*x+c*y+b-q)=norm2 (x-p) (y-q) := by
  have X : c*x-s*y+a-p=c*(x-p)-s*(y-q) := by linear_combination ox
  have Y : s*x+c*y+b-q=s*(x-p)+c*(y-q) := by linear_combination oy
  rw [X,Y]
  unfold norm2
  linear_combination ((x-p)^2+(y-q)^2)*unit

theorem rotation_center {c s a b : ℝ} (nontrivial : (1-c)^2+s^2≠0) :
    ∃ p q, c*p-s*q+a=p ∧ s*p+c*q+b=q := by
  refine ⟨((1-c)*a-s*b)/((1-c)^2+s^2),(s*a+(1-c)*b)/((1-c)^2+s^2),?_,?_⟩ <;>
    field_simp [nontrivial] <;> ring

#print axioms frame_identity
#print axioms equal_two_pin_projection
#print axioms equal_oriented_side
#print axioms transfer_edge
#print axioms rotation_preserves_radius
#print axioms rotation_center
end Erdos132.CongruentFrameRanks
