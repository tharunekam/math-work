import Mathlib

namespace Erdos132.DiameterTrapezoidValuation

/-- In an isosceles trapezoid of bases p,q and height h, the squared
diagonal exceeds the squared leg by p*q. -/
theorem diagonal_leg (p q h : ℝ) :
    h^2+((p+q)/2)^2=(h^2+((p-q)/2)^2)+p*q := by ring

/-- Scalar product of equally oriented diagonals. -/
theorem diagonal_dot (p q h : ℝ) :
    h^2-((p+q)/2)^2=(h^2+((p-q)/2)^2)-(p^2+q^2)/2 := by ring

/-- The three-vector Gram determinant in two real dimensions. -/
theorem rank_two_gram (x y u v r s : ℝ) :
    (x^2+y^2)*(u^2+v^2)*(r^2+s^2)+
      2*(x*u+y*v)*(x*r+y*s)*(u*r+v*s)-
      (x^2+y^2)*(u*r+v*s)^2-
      (u^2+v^2)*(x*r+y*s)^2-
      (r^2+s^2)*(x*u+y*v)^2=0 := by ring

theorem unit_gram (x y u v r s : ℝ)
    (hx : x^2+y^2=1) (hu : u^2+v^2=1) (hr : r^2+s^2=1) :
    1+2*(x*u+y*v)*(x*r+y*s)*(u*r+v*s)-
      (x*u+y*v)^2-(x*r+y*s)^2-(u*r+v*s)^2=0 := by
  have h := rank_two_gram x y u v r s
  rw [hx,hu,hr] at h
  nlinarith

/-- The numerator and odd denominator factor in the normalized fraction
are nonzero modulo two when C is an even power of two. -/
theorem odd_fraction_parts (B C : ZMod 2) (hC : C=0) :
    2*B^2*C^2-C^2-1=1 ∧ B^2*C+1=1 := by
  subst C
  constructor <;> simp <;> decide

theorem normalized_dot_fraction (B C : ℚ) (hB : 0<B) (hC : 0<C) :
    (1-((1/(B*C))^2+(1/B)^2)/2)/(1+1/(B^2*C))=
      (2*B^2*C^2-C^2-1)/(2*C*(B^2*C+1)) := by
  have hb : B≠0 := ne_of_gt hB
  have hc : C≠0 := ne_of_gt hC
  have hBC : B^2*C≠0 := by positivity
  have hden : B^2*C+1≠0 := by positivity
  have hh : 1+1/(B^2*C)≠0 := by positivity
  field_simp [hb,hc,hBC,hden,hh]
  <;> ring

/-- Odd sum of the exponents implies a nonzero odd difference. -/
theorem negative_even_dot_grade (a b : ℤ) (hab : b<a)
    (hodd : (a+b)%2=1) :
    a+b-2*a-1≤ -2 ∧ (a+b-2*a-1)%2=0 := by omega

/-- In the Gram determinant for three unit vectors with rational dot
products of strictly negative EVEN dyadic grades, one of the four
nonconstant terms is uniquely lowest. This contradicts valuation
cancellation. The constant's grade is zero. -/
theorem unique_minimum (x y z : ℤ)
    (hx : x≤ -2) (hy : y≤ -2) (hz : z≤ -2)
    (ex : x%2=0) (ey : y%2=0) (ez : z%2=0) :
    (1+x+y+z<0 ∧ 1+x+y+z<2*x ∧ 1+x+y+z<2*y ∧ 1+x+y+z<2*z) ∨
    (2*x<0 ∧ 2*x<1+x+y+z ∧ 2*x<2*y ∧ 2*x<2*z) ∨
    (2*y<0 ∧ 2*y<1+x+y+z ∧ 2*y<2*x ∧ 2*y<2*z) ∨
    (2*z<0 ∧ 2*z<1+x+y+z ∧ 2*z<2*x ∧ 2*z<2*y) := by omega

/-- Finite cardinality after excluding three doubled fibers. -/
theorem matching_fiber_bound (n occupied doubled : ℕ)
    (hn : n=occupied+doubled) (hocc : occupied≤9) (hd : doubled≤2) :
    n≤11 := by omega

/-- Exact integer cancellation lemma, not an assumed valuation axiom:
factor the lowest power of two and reduce the remaining sum modulo two. -/
theorem min_power_no_cancel {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v : ι → ℕ) (u : ι → ℤ) (i : ι)
    (hi : i ∈ S) (hunit : (u i : ZMod 2)=1)
    (hmin : ∀ j ∈ S, j≠i → v i<v j) :
    (∑ j ∈ S, u j*(2:ℤ)^(v j))≠0 := by
  have hscale : (∑ j ∈ S, u j*(2:ℤ)^(v j))=
      (2:ℤ)^(v i)*(∑ j ∈ S, u j*(2:ℤ)^(v j-v i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hle : v i≤v j := by
      by_cases h : j=i
      · simp [h]
      · exact Nat.le_of_lt (hmin j hj h)
    have hsum : v j=v i+(v j-v i) := by omega
    calc
      u j*(2:ℤ)^(v j)=u j*(2:ℤ)^(v i+(v j-v i)) := by rw [← hsum]
      _ = (2:ℤ)^(v i)*(u j*(2:ℤ)^(v j-v i)) := by rw [pow_add]; ring
  intro hz
  rw [hscale] at hz
  have hs : (∑ j ∈ S, u j*(2:ℤ)^(v j-v i))=0 :=
    (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
  have hm : (∑ j ∈ S, (u j : ZMod 2)*(2:ZMod 2)^(v j-v i))=0 := by
    simpa [map_sum] using congrArg (Int.castRingHom (ZMod 2)) hs
  have htwo : (2:ZMod 2)=0 := by decide
  have hone : (∑ j ∈ S, (u j : ZMod 2)*(2:ZMod 2)^(v j-v i))=1 := by
    rw [Finset.sum_eq_single i]
    · simp [hunit]
    · intro j hj hji
      have hpos : v j-v i≠0 := by
        have := hmin j hj hji
        omega
      simp [htwo,zero_pow hpos]
    · intro hn
      exact (hn hi).elim
  exact one_ne_zero (hone.symm.trans hm)

/-- Clear the denominators of the Gram determinant for three unit vectors.
When g_i has denominator grade 2*x_i, these are the five integer term
grades after multiplying by a common squared denominator. -/
def gramGrades (x y z : ℕ) : Fin 5 → ℕ :=
  ![4*(x+y+z),1+2*(x+y+z),4*(y+z),4*(x+z),4*(x+y)]

theorem cleared_gram_unique_grade (x y z : ℕ)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    ∃ i : Fin 5, ∀ j : Fin 5, j≠i →
      gramGrades x y z i<gramGrades x y z j := by
  have h :
      (1+2*(x+y+z)<4*(x+y+z) ∧ 1+2*(x+y+z)<4*(y+z) ∧
        1+2*(x+y+z)<4*(x+z) ∧ 1+2*(x+y+z)<4*(x+y)) ∨
      (4*(y+z)<4*(x+y+z) ∧ 4*(y+z)<1+2*(x+y+z) ∧
        4*(y+z)<4*(x+z) ∧ 4*(y+z)<4*(x+y)) ∨
      (4*(x+z)<4*(x+y+z) ∧ 4*(x+z)<1+2*(x+y+z) ∧
        4*(x+z)<4*(y+z) ∧ 4*(x+z)<4*(x+y)) ∨
      (4*(x+y)<4*(x+y+z) ∧ 4*(x+y)<1+2*(x+y+z) ∧
        4*(x+y)<4*(y+z) ∧ 4*(x+y)<4*(x+z)) := by omega
  rcases h with h | h | h | h
  · refine ⟨1, ?_⟩
    intro j hj
    fin_cases j <;> simp_all [gramGrades] <;> omega
  · refine ⟨2, ?_⟩
    intro j hj
    fin_cases j <;> simp_all [gramGrades] <;> omega
  · refine ⟨3, ?_⟩
    intro j hj
    fin_cases j <;> simp_all [gramGrades] <;> omega
  · refine ⟨4, ?_⟩
    intro j hj
    fin_cases j <;> simp_all [gramGrades] <;> omega

/-- A concrete denominator-cleared Gram polynomial cannot vanish when
all six numerator and denominator units are odd. -/
theorem cleared_gram_nonzero (a b c d e f : ℤ) (x y z : ℕ)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (ha : (a : ZMod 2)=1) (hb : (b : ZMod 2)=1) (hc : (c : ZMod 2)=1)
    (hd : (d : ZMod 2)=1) (he : (e : ZMod 2)=1) (hf : (f : ZMod 2)=1) :
    d^2*e^2*f^2*(2:ℤ)^(4*(x+y+z))+
      a*b*c*d*e*f*(2:ℤ)^(1+2*(x+y+z))-
      a^2*e^2*f^2*(2:ℤ)^(4*(y+z))-
      b^2*d^2*f^2*(2:ℤ)^(4*(x+z))-
      c^2*d^2*e^2*(2:ℤ)^(4*(x+y))≠0 := by
  let coeff : Fin 5 → ℤ :=
    ![d^2*e^2*f^2,a*b*c*d*e*f,-(a^2*e^2*f^2),
      -(b^2*d^2*f^2),-(c^2*d^2*e^2)]
  have hunit (i : Fin 5) : (coeff i : ZMod 2)=1 := by
    fin_cases i <;> simp [coeff,ha,hb,hc,hd,he,hf] <;> decide
  obtain ⟨i,hi⟩ := cleared_gram_unique_grade x y z hx hy hz
  have hh := min_power_no_cancel (Finset.univ : Finset (Fin 5))
    (gramGrades x y z) coeff i (Finset.mem_univ i) (hunit i)
    (fun j _ hj => hi j hj)
  have hsum : (∑ j : Fin 5, coeff j*(2:ℤ)^(gramGrades x y z j))=
      d^2*e^2*f^2*(2:ℤ)^(4*(x+y+z))+
      a*b*c*d*e*f*(2:ℤ)^(1+2*(x+y+z))-
      a^2*e^2*f^2*(2:ℤ)^(4*(y+z))-
      b^2*d^2*f^2*(2:ℤ)^(4*(x+z))-
      c^2*d^2*e^2*(2:ℤ)^(4*(x+y)) := by
    simp [Fin.sum_univ_succ,coeff,gramGrades]
    <;> ring
  intro hzero
  exact hh (hsum.trans hzero)

/-- Rational denominator clearing, with only the denominators' nonzero
hypotheses. Combine with cleared_gram_nonzero. -/
theorem clear_rational_gram (a b c d e f : ℚ)
    (hd : d≠0) (he : e≠0) (hf : f≠0)
    (h : 1+2*(a/d)*(b/e)*(c/f)-(a/d)^2-(b/e)^2-(c/f)^2=0) :
    d^2*e^2*f^2+2*a*b*c*d*e*f-a^2*e^2*f^2-b^2*d^2*f^2-c^2*d^2*e^2=0 := by
  have h' : (1+2*(a/d)*(b/e)*(c/f)-(a/d)^2-(b/e)^2-(c/f)^2)*
      (d^2*e^2*f^2)=
      d^2*e^2*f^2+2*a*b*c*d*e*f-a^2*e^2*f^2-b^2*d^2*f^2-c^2*d^2*e^2 := by
    field_simp [hd,he,hf]
    <;> ring
  rw [h,zero_mul] at h'
  exact h'.symm

end Erdos132.DiameterTrapezoidValuation
#print axioms Erdos132.DiameterTrapezoidValuation.diagonal_leg
#print axioms Erdos132.DiameterTrapezoidValuation.diagonal_dot
#print axioms Erdos132.DiameterTrapezoidValuation.rank_two_gram
#print axioms Erdos132.DiameterTrapezoidValuation.unit_gram
#print axioms Erdos132.DiameterTrapezoidValuation.odd_fraction_parts
#print axioms Erdos132.DiameterTrapezoidValuation.normalized_dot_fraction
#print axioms Erdos132.DiameterTrapezoidValuation.negative_even_dot_grade
#print axioms Erdos132.DiameterTrapezoidValuation.unique_minimum
#print axioms Erdos132.DiameterTrapezoidValuation.matching_fiber_bound

#print axioms Erdos132.DiameterTrapezoidValuation.min_power_no_cancel
#print axioms Erdos132.DiameterTrapezoidValuation.cleared_gram_unique_grade
#print axioms Erdos132.DiameterTrapezoidValuation.cleared_gram_nonzero
#print axioms Erdos132.DiameterTrapezoidValuation.clear_rational_gram
