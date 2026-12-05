import Init.Data.Rat.Lemmas

namespace W122.SplitIsogenies

theorem quotient_two_numerator (x a b : Rat) :
    (x^2+a*x+b)*(x^2-b)^2 =
      (x^2+a*x+b)*((x^2+b)^2-4*b*x^2) := by grind

theorem split_two_roots (z a s : Rat) :
    z*((z-a)^2-4*s^2)=z*(z-(a-2*s))*(z-(a+2*s)) := by grind

theorem translated_cubic (x t a b c : Rat) :
    (x+t)^3+a*(x+t)^2+b*(x+t)+c =
    x^3+(3*t+a)*x^2+(3*t^2+2*a*t+b)*x+(t^3+a*t^2+b*t+c) := by grind

theorem quotient_three_numerator (w u v k : Rat) :
    let z := w^3+2*v*w+4*k
    let d := w^3-2*v*w-8*k
    (w^3+u*w^2+v*w+k)*d^2 -
        (z^3+u*w^2*z^2-9*v*w^4*z-(27*k+8*u*v)*w^6) =
      2*w^2*(4*k*u-v^2)*(6*k+2*v*w-3*w^3) := by grind

theorem quotient_three_equation (w u v k : Rat) (h : v^2=4*k*u) :
    let z := w^3+2*v*w+4*k
    let d := w^3-2*v*w-8*k
    (w^3+u*w^2+v*w+k)*d^2 =
      z^3+u*w^2*z^2-9*v*w^4*z-(27*k+8*u*v)*w^6 := by
  have h' := quotient_three_numerator w u v k
  simp [h] at h'
  grind

#print axioms quotient_two_numerator
#print axioms split_two_roots
#print axioms translated_cubic
#print axioms quotient_three_numerator
#print axioms quotient_three_equation

end W122.SplitIsogenies
