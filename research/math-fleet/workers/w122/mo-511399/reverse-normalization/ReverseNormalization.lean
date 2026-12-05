import Init.Data.Rat.Lemmas

namespace W122.ReverseNormalization

theorem recover_linear_factor {o e h a n : Rat} (h1 : h=a*(o-e)) :
    (o+h*n)-e=(o-e)*(1+a*n) := by grind

theorem ratio_at_mark {o w e h a x : Rat} (h1 : h=a*(o-e)) (h2 : w=o+h*x) :
    w-e=(o-e)*(1+a*x) := by grind

theorem quotient_divisor {W D q r : Int} (h : (W+D)*q=(W+D*q)*r) :
    W+D*q ∣ W*(W+D) := by
  exact ⟨W+D-D*r,by grind⟩

theorem harmonic_shape {g a b c p q : Int} (hg : g≠0) (ha : g*a=p*(p-q))
    (hb : g*b=p^2-q^2) (hc : g*c=p*(p+q)) : 2*a*c=b*(a+c) := by
  have nz : g*g≠0 := Int.mul_ne_zero hg hg
  apply Int.eq_of_mul_eq_mul_left nz
  grind

theorem harmonic_fraction {a b c : Int} (h : 2*a*c=b*(a+c)) :
    (2*a-b)*c=a*b := by grind

#print axioms recover_linear_factor
#print axioms ratio_at_mark
#print axioms quotient_divisor
#print axioms harmonic_shape
#print axioms harmonic_fraction

theorem pole_affine {e f g x Z : Rat} (hx : (x-e)*Z=1) :
    (e+(e-f)*(e-g)*Z-e)*(x-e)=(e-f)*(e-g) := by grind

theorem pole_branch_swap {e f g Z : Rat} (hf : (f-e)*Z=1) :
    e+(e-f)*(e-g)*Z=g := by grind

#print axioms pole_affine
#print axioms pole_branch_swap
end W122.ReverseNormalization
