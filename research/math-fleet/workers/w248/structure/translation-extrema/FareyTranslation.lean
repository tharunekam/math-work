import AntipodalTranslation

namespace MO515077.FareyTranslation

open MO515077.AntipodalTranslation

/-- If q*k−r=p*n, then the upper-right entry of qWT^(−r/q)
has an exact integral quotient by n. -/
theorem upper_right (n p q r k a b : Int) (hr : q*k-r=p*n) :
    q*(k+n*b)-r*(1+n*a)=n*(p+q*b-r*a) := by
  calc
    _ = (q*k-r)+n*(q*b-r*a) := by grind
    _ = _ := by rw [hr]; grind

/-- The full matrix clearing-denominator representation, including the
bottom-right shear. -/
theorem all_entries (n p q r k a b c d : Int) (hr : q*k-r=p*n) :
    q*(1+n*a)=q+n*(q*a) ∧
    q*(k+n*b)-r*(1+n*a)=n*(p+q*b-r*a) ∧
    q*(n*c)=n*(q*c) ∧
    q*(1+n*d)-r*(n*c)=q+n*(q*d-r*c) := by
  exact ⟨by grind, upper_right n p q r k a b hr, by grind, by grind⟩

/-- The determinant after a rational upper shear still clears to q². -/
theorem det_cleared_shear (q r a b c d : Int) (h : a*d-b*c=1) :
    (q*a)*(q*d-r*c)-(q*b-r*a)*(q*c)=q*q := by
  calc
    _ = q*q*(a*d-b*c) := by grind
    _ = _ := by rw [h]; grind

/-- This is the actual q-dependent trace congruence for integral lifts of
a standard translation, valid without coprimality of n and q. -/
theorem farey_trace (n p q r k a b c d : Int) (hn : n ≠ 0)
    (hr : q*k-r=p*n)
    (hdet : (1+n*a)*(1+n*d)-(k+n*b)*(n*c)=1) :
    q*(q*((1+n*a)+(1+n*d))-r*(n*c)) =
      2*q*q-n*n*((q*a)*(q*d-r*c)-(p+q*b-r*a)*(q*c)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := all_entries n p q r k a b c d hr
  have he := det_cleared_shear q r (1+n*a) (k+n*b) (n*c) (1+n*d) hdet
  rw [h₁,h₂,h₃,h₄] at he
  have ht := scaled_matrix_trace n q (q*a) (p+q*b-r*a) (q*c) (q*d-r*c) hn he
  calc
    _ = q*((q+n*(q*a))+(q+n*(q*d-r*c))) := by grind
    _ = _ := ht

/-- A nonzero integer determinant forces one side of the trace gap. -/
theorem nonzero_trace_gap (n q t z : Int) (h : t=2*q*q-n*n*z) (hz : z ≠ 0) :
    t ≤ 2*q*q-n*n ∨ 2*q*q+n*n ≤ t := by
  have hn : 0 ≤ n*n := by cases n <;> exact Int.natCast_nonneg _
  by_cases hpos : 0<z
  · have one : (1:Int) ≤ z := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left one hn
    rw [Int.mul_one] at hmul
    exact Or.inl (by omega)
  · have neg : z ≤ (-1:Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left neg hn
    have hneg : n*n*(-1) = -(n*n) := by grind
    rw [hneg] at hmul
    exact Or.inr (by omega)

#print axioms upper_right
#print axioms all_entries
#print axioms det_cleared_shear
#print axioms farey_trace
#print axioms nonzero_trace_gap

end MO515077.FareyTranslation
