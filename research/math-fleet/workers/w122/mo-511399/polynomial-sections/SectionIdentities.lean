import Init
namespace SixInputs.PolynomialSections

theorem resultant (x t : Int) :
    x*(1+x*(t-1)^2) - (1+x*t)*(x*t-2*x-1) = x^2+3*x+1 := by grind only

theorem sextic (s : Int) :
    (s*(2-s^2))^2-1=(s^2-1)*(s^4-3*s^2+1) := by grind only

theorem normalized_pell (s p v h H : Int)
    (hb : 1-s^2*p^2=(1-s^2)*h*v^2)
    (hh : H^2-1=(s^2-1)*h) :
    (s*p)^2-(H^2-1)*v^2=1 := by
  rw [hh]
  grind only

theorem pell_descent (f g h : Int) (eq : f^2-(h^2-1)*g^2=1) :
    (f-h*g)*(f+h*g)=1-g^2 ∧
    (h*(f-h*g)+g)^2-(h^2-1)*(h*g-f)^2=1 := by
  constructor <;> grind only

theorem degenerate (x : Int) :
    (1+x)*(1+x*0)*(1+x*(0-1)^2)=(x+1)^2 ∧
    (1+x)*(1+x*1)*(1+x*(1-1)^2)=(x+1)^2 := by constructor <;> grind only

theorem regular (x : Int) :
    (1+x)*(1+x*(x+3))*(1+x*(x+2)^2)=((x+1)*(x^2+3*x+1))^2 := by grind only

theorem doubled (x : Int) :
    (1+x)*(1+x*(4*x+4))*(1+x*(4*x+3)^2)=((x+1)*(2*x+1)*(4*x+1))^2 := by grind only

end SixInputs.PolynomialSections
