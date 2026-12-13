import Mathlib

namespace W32ExceptionalTriple

theorem moduli_difference (T k : ℤ) :
    ((T+k)^2+T^2)-((T-k)^2+T^2)=4*T*k := by ring

theorem moduli_product (T k : ℤ) :
    ((T-k)^2+T^2)*((T+k)^2+T^2)=4*T^4+k^4 := by ring

theorem gram_reduction (T k a b c : ℤ) :
    a*((T+k)^2+T^2)+b*((T-k)^2+T^2)+c*T =
      (a+b)*(2*T^2+k^2)+(2*k*(a-b)+c)*T := by ring

theorem cross_equal (T k : ℤ) :
    let q2 := (T-k)^2+T^2
    let q3 := (T+k)^2+T^2
    let a := q2*q3
    let b := T*q3
    let c := T*q2
    (2*k*(b-c))^2+(-a-k*(b-c))^2 =
      (-a+k*(b-c))^2+(2*k*(b+c))^2 := by
  dsimp
  ring

theorem cross_formula (T k : ℤ) :
    let q2 := (T-k)^2+T^2
    let q3 := (T+k)^2+T^2
    let a := q2*q3
    let b := T*q3
    let c := T*q2
    (2*k*(b-c))^2+(-a-k*(b-c))^2 =
      (8*T^2*k^2)^2+(2*T^2+k^2)^4 := by
  dsimp
  ring

theorem cross_mod_k (T k : ℤ) :
    k ∣ ((8*T^2*k^2)^2+(2*T^2+k^2)^4)-16*T^8 := by
  refine ⟨64*T^4*k^3+32*T^6*k+24*T^4*k^3+8*T^2*k^5+k^7, ?_⟩
  ring

end W32ExceptionalTriple

#print axioms W32ExceptionalTriple.moduli_difference
#print axioms W32ExceptionalTriple.moduli_product
#print axioms W32ExceptionalTriple.gram_reduction
#print axioms W32ExceptionalTriple.cross_equal
#print axioms W32ExceptionalTriple.cross_formula
#print axioms W32ExceptionalTriple.cross_mod_k
