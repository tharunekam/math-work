import Mathlib
namespace Erdos132.SplitAnchoredGram
theorem projection_identity (a b c d e f g h : ℝ) :
    ((a*a+b*b)*(c*c+d*d)-(a*c+b*d)^2) *
      ((a*a+b*b)*(e*g+f*h)-(a*e+b*f)*(a*g+b*h)) =
    ((a*a+b*b)*(c*e+d*f)-(a*c+b*d)*(a*e+b*f)) *
      ((a*a+b*b)*(c*g+d*h)-(a*c+b*d)*(a*g+b*h)) := by ring
theorem four_chord_projection (D U V W X Y Z a b c d e f g h : ℝ)
    (ha : a*a+b*b=D) (hb : c*c+d*d=D)
    (hc : e*e+f*f=D) (hd : g*g+h*h=D)
    (hu : U=(a-c)^2+(b-d)^2) (hv : V=(a-e)^2+(b-f)^2)
    (hw : W=(a-g)^2+(b-h)^2) (hx : X=(c-e)^2+(d-f)^2)
    (hy : Y=(c-g)^2+(d-h)^2) (hz : Z=(e-g)^2+(f-h)^2) :
    ((2*D)^2-(2*D-U)^2) *
      (2*D*(2*D-Z)-(2*D-V)*(2*D-W)) =
    (2*D*(2*D-X)-(2*D-U)*(2*D-V)) *
      (2*D*(2*D-Y)-(2*D-U)*(2*D-W)) := by
  have u : a*c+b*d=D-U/2 := by nlinarith [ha,hb,hu]
  have v : a*e+b*f=D-V/2 := by nlinarith [ha,hc,hv]
  have w : a*g+b*h=D-W/2 := by nlinarith [ha,hd,hw]
  have x : c*e+d*f=D-X/2 := by nlinarith [hb,hc,hx]
  have y : c*g+d*h=D-Y/2 := by nlinarith [hb,hd,hy]
  have z : e*g+f*h=D-Z/2 := by nlinarith [hc,hd,hz]
  have q := projection_identity a b c d e f g h
  rw [ha,hb,u,v,w,x,y,z] at q
  linear_combination 16*q
theorem chord_unique (D U V W X Y Z₁ Z₂ : ℝ)
    (hD : 0 < D) (hU : 0 < U) (h4 : U < 4*D)
    (h₁ : ((2*D)^2-(2*D-U)^2) *
      (2*D*(2*D-Z₁)-(2*D-V)*(2*D-W)) =
    (2*D*(2*D-X)-(2*D-U)*(2*D-V)) *
      (2*D*(2*D-Y)-(2*D-U)*(2*D-W)))
    (h₂ : ((2*D)^2-(2*D-U)^2) *
      (2*D*(2*D-Z₂)-(2*D-V)*(2*D-W)) =
    (2*D*(2*D-X)-(2*D-U)*(2*D-V)) *
      (2*D*(2*D-Y)-(2*D-U)*(2*D-W))) :
    Z₁=Z₂ := by
  have h : (2*D*U*(4*D-U))*(Z₂-Z₁)=0 := by
    linear_combination h₁-h₂
  have hp : 0 < 2*D*U*(4*D-U) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hD) hU) (sub_pos.mpr h4)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt hp))).symm
end Erdos132.SplitAnchoredGram
#print axioms Erdos132.SplitAnchoredGram.projection_identity
#print axioms Erdos132.SplitAnchoredGram.four_chord_projection
#print axioms Erdos132.SplitAnchoredGram.chord_unique
