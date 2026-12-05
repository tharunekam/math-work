import Init

namespace SplitCubic

private def b (s w : Int) := s^2*(s+1)*w-2*s-1
private def R (s w : Int) := s^2*(s-1)*w-2*s+1
private def c (s w : Int) := 1+(s-1)*w*b s w

theorem parameter_root (s w : Int) :
    (1+R s w)*(1+b s w*R s w)*(1+c s w*R s w)=
      (s*(s-1)*(s^2*w-2)*(s^2*w-1)*((s^2-1)*w-2))^2 := by
  have e1 : 1+R s w=(s-1)*(s^2*w-2) := by dsimp [R]; grind
  have e2 : 1+b s w*R s w=(s^2*w-2)*s^2*((s^2-1)*w-2) := by dsimp [b,R]; grind
  have e3 : 1+c s w*R s w=(s-1)*(s^2*w-1)^2*((s^2-1)*w-2) := by dsimp [c,b,R]; grind
  rw [e3,e2,e1]
  grind

theorem discriminant (s w y : Int)
    (h : y^2 = (s^2-1)*(s^2+4*s-1)*w^2 - 4*(s-1)*(s+3)*w+4) :
    let u:=(s+1)*(s^2+2*s-1)*w-2*s-4
    let v:=s^2*(s+1)^2*w^2-(s+1)*(s^2+4*s+1)*w+2*s+3
    u^2-4*v=((s+1)*y)^2 := by
  dsimp only
  have a : ((s+1)*y)^2=(s+1)^2*y^2 := by grind
  rw [a,h]
  grind

theorem andrasek_section (s : Int) :
    (((s-1)*(s+3))*(s+3)+2)^2 =
      (s^2-1)*(s^2+4*s-1)*(s+3)^2-4*(s-1)*(s+3)*(s+3)+4 := by grind

theorem discriminant_square_gap (s : Int) :
    (s^2-1)*(s^2+4*s-1) = ((s-1)*(s+3))^2+8*(s-1) := by grind

end SplitCubic

#print axioms SplitCubic.parameter_root
#print axioms SplitCubic.discriminant
#print axioms SplitCubic.andrasek_section
#print axioms SplitCubic.discriminant_square_gap
