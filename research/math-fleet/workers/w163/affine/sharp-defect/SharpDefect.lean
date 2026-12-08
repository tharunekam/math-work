import Mathlib

namespace W163.SharpDefect

theorem squareCharTwo {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (x a : K) :
    (x + a)^2 = x^2 + a^2 := by
  calc
    (x + a)^2 = x^2 + a^2 + (2 : K)*x*a := by ring
    _ = x^2 + a^2 := by rw [h2]; ring

theorem fourthCharTwo {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (x a : K) :
    (x + a)^4 = x^4 + a^4 := by
  calc
    (x + a)^4 = ((x+a)^2)^2 := by ring
    _ = (x^2+a^2)^2 := by rw [squareCharTwo h2 x a]
    _ = (x^2)^2+(a^2)^2 := squareCharTwo h2 _ _
    _ = x^4+a^4 := by ring

theorem fifthDerivative {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (x a : K) :
    (x+a)^5+x^5 = a^5+a*x^4+a^4*x := by
  calc
    (x+a)^5+x^5 = (x+a)^4*(x+a)+x^5 := by ring
    _ = (x^4+a^4)*(x+a)+x^5 := by rw [fourthCharTwo h2 x a]
    _ = a^5+a*x^4+a^4*x+(2 : K)*x^5 := by ring
    _ = a^5+a*x^4+a^4*x := by rw [h2]; ring

theorem translatedDerivative {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    (x a h : K) :
    (x+h+a)^5+(x+h)^5 = ((x+a)^5+x^5)+(a*h^4+a^4*h) := by
  rw [fifthDerivative h2 (x+h) a, fifthDerivative h2 x a, fourthCharTwo h2 x h]
  ring

theorem exactSlack (Q u L R delta : ℕ)
    (hQ : Q = u + 6*L) (hd : delta+R=L) :
    6*delta+u+6*R=Q := by omega

theorem leadingSandwich (n Q L R delta : ℕ)
    (hQ : Q=6*L) (hd : delta+R=L) (hr : R≤n) :
    6*delta≤Q ∧ Q≤6*delta+6*n := by omega

#print axioms squareCharTwo
#print axioms fourthCharTwo
#print axioms fifthDerivative
#print axioms translatedDerivative
#print axioms exactSlack
#print axioms leadingSandwich

end W163.SharpDefect
