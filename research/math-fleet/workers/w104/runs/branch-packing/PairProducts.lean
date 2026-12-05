prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas

namespace MathFleet.W104.PairProducts
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

/-- The two derivative numerators have a norm difference as product. -/
theorem numerator_product {a a' z z' : K} (same_trace : a+a'=z+z') :
    (a+z)*(a+z')=a*a'+z*z' := by grind

theorem denominator_product (v z : K) :
    (v+z)*(v+z+1)=v*(v+1)+z*(z+1) := by grind

omit [IsCharP K 2] in
private theorem cancel_denominator {u v den : K} (h : u*den=v*den) (hd : den≠0) :
    u=v := by
  calc u = u*(den*den⁻¹) := by rw [Field.mul_inv_cancel hd]; grind
       _ = (u*den)*den⁻¹ := by grind
       _ = (v*den)*den⁻¹ := by rw [h]
       _ = v*(den*den⁻¹) := by grind
       _ = v := by rw [Field.mul_inv_cancel hd]; grind

omit [IsCharP K 2] in
private theorem quotient_times {u den : K} (hd : den≠0) : (u/den)*den=u := by
  calc (u/den)*den = u*(den*den⁻¹) := by rw [Field.div_eq_mul_inv]; grind
       _ = u := by rw [Field.mul_inv_cancel hd]; grind

/-- Two noninitial output labels have a normalized base derivative as product,
    for every multiplicative function on a characteristic-two field. -/
theorem normalized_pair_product (f : K → K) (mul : ∀ x y, f (x*y)=f x*f y)
    {v z b c U V : K}
    (hU : U=v*(v+1)) (hV : V=z*(z+1))
    (hden : U+V≠0) (himage : f (U+V)≠0)
    (same_trace : f v+f (v+1)=f z+f (z+1))
    (left_label : b*f (v+z)=f v+f z)
    (right_label : c*f (v+z+1)=f v+f (z+1)) :
    b*c=f (U/(U+V))+f (V/(U+V)) := by
  have den : (v+z)*(v+z+1)=U+V := by rw [hU,hV]; exact denominator_product v z
  have num := numerator_product same_trace
  have left : (b*c)*f (U+V)=f U+f V := by
    calc (b*c)*f (U+V) = (b*f (v+z))*(c*f (v+z+1)) := by rw [←den,mul]; grind
         _ = (f v+f z)*(f v+f (z+1)) := by rw [left_label,right_label]
         _ = f U+f V := by rw [num,hU,hV,mul,mul]
  have a : f (U/(U+V))*f (U+V)=f U := by rw [←mul,quotient_times hden]
  have e : f (V/(U+V))*f (U+V)=f V := by rw [←mul,quotient_times hden]
  apply cancel_denominator (den:=f (U+V)) _ himage
  calc (b*c)*f (U+V) = f U+f V := left
       _ = (f (U/(U+V))+f (V/(U+V)))*f (U+V) := by
         calc f U+f V = f (U/(U+V))*f (U+V)+f (V/(U+V))*f (U+V) := by rw [a,e]
              _ = _ := by grind

#print axioms numerator_product
#print axioms denominator_product
#print axioms normalized_pair_product
end MathFleet.W104.PairProducts
