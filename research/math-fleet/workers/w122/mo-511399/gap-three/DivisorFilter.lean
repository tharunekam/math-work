/-! # A divisor filter for two shifted linear factors in a common square class

If the factors are `a*x + 1 = s*u²` and `(a+d)*x + 1 = s*v²`, put
`h = v-u` and `k = v+u`. When `d = s*q`, every possible `k` divides
`q*(s*h²-4)`. The exceptional positive case in which this last value
vanishes is treated separately when the third factor is also a square.
-/
namespace SixInputs.GapSieve

theorem factor_difference (a d x s u v : Int)
    (hu : a * x + 1 = s * u ^ 2)
    (hv : (a + d) * x + 1 = s * v ^ 2) :
    d * x = s * (v - u) * (v + u) := by
  grind

theorem divisor_identity (a d q x s u v : Int) (hs : s ≠ 0) (hd : d = s*q)
    (hu : a * x + 1 = s * u ^ 2)
    (hv : (a + d) * x + 1 = s * v ^ 2) :
    q * (s * (v-u)^2 - 4) =
      (v+u) * ((4*a + 2*d) * (v-u) - d * (v+u)) := by
  have hx := factor_difference a d x s u v hu hv
  have hx' : q*x = (v-u)*(v+u) := by
    apply Int.eq_of_mul_eq_mul_left hs
    grind
  have first : q*(s*u^2-1) = a*((v-u)*(v+u)) := by
    rw [← hx', ← hu]
    grind
  grind

theorem sum_divides (a d q x s u v : Int) (hs : s ≠ 0) (hd : d = s*q)
    (hu : a * x + 1 = s * u ^ 2)
    (hv : (a + d) * x + 1 = s * v ^ 2) :
    (v+u) ∣ q * (s * (v-u)^2 - 4) :=
  ⟨_, divisor_identity a d q x s u v hs hd hu hv⟩

/-- In the case `s=1`, `v=u+2`, the third square gives a difference of
squares equal to a constant depending only on the coefficient gaps. -/
theorem exceptional_identity (a d e x u w : Int)
    (hu : a*x+1 = u^2) (hv : (a+d)*x+1 = (u+2)^2)
    (hw : (a+e)*x+1 = w^2) :
    (d*w - (d*u+2*e)) * (d*w + (d*u+2*e)) = 4*e*(d-e) := by
  have hdx : d*x = 4*(u+1) := by grind
  have he : w^2 - u^2 = e*x := by grind
  have ht : d^2*(w^2-u^2) = 4*d*e*(u+1) := by
    rw [he]
    calc
      d^2*(e*x) = (d*e)*(d*x) := by grind
      _ = _ := by rw [hdx]; grind
  grind

#print axioms factor_difference
#print axioms divisor_identity
#print axioms sum_divides
#print axioms exceptional_identity

end SixInputs.GapSieve
