import Mathlib

namespace Fleet661

/-- The active one-sided product alone is bounded by the full varying product. -/
theorem activeOneSided_product_bound (P M E H C : ℝ)
    (hM : 1≤M) (hE : E≤H*C) (h : (P*M)^2≤4*E) :
    P^2≤4*H*C := by
  have hm : 0≤M^2-1 := by nlinarith only [sq_nonneg (M-1),hM]
  have hp := mul_nonneg (sq_nonneg P) hm
  nlinarith only [hp,h,hE]

/-- Complementary active products cannot both lie below the singleton threshold. -/
theorem activeOneSided_complement (P A B C H : ℝ)
    (hP : P=A*B) (h : P>4*C*H) :
    A^2>4*C*H ∨ B^2>4*C*H := by
  by_cases hA : A^2>4*C*H
  · exact Or.inl hA
  · right
    by_contra! hB
    have hA' : A^2≤4*C*H := le_of_not_gt hA
    nlinarith only [sq_nonneg (A-B),hA',hB,hP,h]

/-- Rearranged weighted Plotkin bound with the active one-sided log weight. -/
theorem activeOneSided_weighted_fiber (W V A C t : ℝ)
    (hd : 0<W+4*A-V-2*C)
    (h : 2*(t-1)*(2*W+2*A-C)≤t*(3*W+V)) :
    t≤1+(3*W+V)/(W+4*A-V-2*C) := by
  have hb : (t-1)*(W+4*A-V-2*C)≤3*W+V := by
    nlinarith only [h]
  have hc := (le_div_iff₀ hd).mpr hb
  linarith only [hc]

/-- Five axes sharing a residue impose a stronger one-sided log cost. -/
theorem activeOneSided_five_weight (W V A C T : ℝ)
    (hlo : 10*(2*W+2*A-C)≤T) (hhi : T≤6*(3*W+V)) :
    W+10*A≤3*V+5*C := by
  linarith only [hlo,hhi]

/-- Flipped roots sharing the actual residual force the vector to be 2i. -/
theorem chordInverse_equal_residual_components {K : Type*} [Field K]
    (a b t : K) (ht : t≠0) (h2 : (2:K)≠0)
    (hm : a-b*t= -2*t) (hp : a+b*t=2*t) :
    a=0 ∧ b=2 := by
  have ha : 2*a=0 := by linear_combination hm+hp
  have hb : (2*t)*(b-2)=0 := by linear_combination hp-hm
  exact ⟨(mul_eq_zero.mp ha).resolve_left h2,
    sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (mul_ne_zero h2 ht))⟩

/-- The exact scalar displacement enforces the inverse congruence. -/
theorem chordInverse_congruence {K : Type*} [Field K] (a b l M : K)
    (ha : a≠0) (hN : a^2+b^2=0) (h : b^2*l*M=a) :
    1+a*l*M=0 := by
  have hh : a*(1+a*l*M)=0 := by linear_combination (l*M)*hN-h
  exact (mul_eq_zero.mp hh).resolve_left ha

/-- The inverse congruence conversely supplies the required split displacement. -/
theorem chordInverse_reverse {K : Type*} [Field K] (a b l M : K)
    (hN : a^2+b^2=0) (h : 1+a*l*M=0) :
    b^2*l*M=a := by
  linear_combination (l*M)*hN-a*h

end Fleet661
