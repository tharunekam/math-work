
namespace Fleet661

/-- The three-term AP gives a genuine cross-distance resonance. -/
theorem reciprocalAP_actual_norm (q t : ℤ) :
    (2*q*t)^2+(q^2-t^2)^2=(q^2+t^2)^2 := by ring

/-- The AP coefficient row relation is an exact integer equality. -/
theorem reciprocalAP_row_relation (p q r W : ℤ) (h : p+r=2*q) :
    W*r-2*W*q+W*p=0 := by linear_combination W*h

end Fleet661
