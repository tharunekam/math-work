import Mathlib

namespace Erdos132.ExceptionalOrbitAnchor

theorem rank_one_mixed_impossible {F : Type*} [Field F]
    (h3 : (3:F)=0) (t r : F) (hr : r≠1) (ht : t^2=r) (ht0 : t≠0)
    (hc : (t-1)^2=1 ∨ (t-1)^2=r) : False := by
  rcases hc with hc | hc
  · have hh : t*(t+1)=0 := by linear_combination hc+t*h3
    have hz : t+1=0 := (mul_eq_zero.mp hh).resolve_left ht0
    apply hr
    linear_combination -ht+(t-1)*hz
  · have hh : t+1=0 := by linear_combination hc-ht+t*h3
    apply hr
    linear_combination -ht+(t-1)*hh

/-- Coefficient separation for an irrational real number. -/
theorem rational_coeff_unique (g : ℝ)
    (hg : ¬ ∃ q : ℚ, (q:ℝ)=g) (a b : ℚ)
    (h : (a:ℝ)+(b:ℝ)*g=0) : b=0 ∧ a=0 := by
  by_cases hb : b=0
  · subst b
    have ha : (a:ℝ)=0 := by simpa using h
    exact ⟨rfl, by exact_mod_cast ha⟩
  · exfalso
    apply hg
    refine ⟨-a/b, ?_⟩
    have hb' : (b:ℝ)≠0 := by exact_mod_cast hb
    push_cast
    apply (div_eq_iff hb').2
    linear_combination -h

/-- Cross-line ratio: the irrational coefficient fixes the ratio,
and comparing rational parts gives the product identity. -/
theorem rectangle_product (s1 s2 t U V R : ℝ) (hs1 : s1≠s2)
    (hs2 : s2≠0) (hR : s1=R*s2)
    (h : s1^2*U+t^2*V=R*(s2^2*U+t^2*V)) :
    s1*s2*U=t^2*V := by
  have hmul : (s1-s2)*(s1*s2*U-t^2*V)=0 := by
    linear_combination s2*h-(s2^2*U+t^2*V)*hR
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hs1))

theorem rectangle_two_columns (s1 s2 t1 t2 U V R1 R2 R3 : ℝ)
    (hs1 : s1≠s2) (hs2 : s2≠0) (ht : t1≠t2) (ht2 : t2≠0)
    (hV : V≠0) (hR3 : 0<R3)
    (h1 : s1=R1*s2) (h2 : s1=R2*s2) (h3 : t1=R3*t2)
    (e1 : s1^2*U+t1^2*V=R1*(s2^2*U+t1^2*V))
    (e2 : s1^2*U+t2^2*V=R2*(s2^2*U+t2^2*V)) : False := by
  have p1 := rectangle_product s1 s2 t1 U V R1 hs1 hs2 h1 e1
  have p2 := rectangle_product s1 s2 t2 U V R2 hs1 hs2 h2 e2
  have hh : (t1-t2)*((t1+t2)*V)=0 := by linear_combination p2-p1
  have hz := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ht)
  have hsum : t1+t2=0 := (mul_eq_zero.mp hz).resolve_right hV
  have hp : (R3+1)*t2=0 := by linear_combination hsum-h3
  have hRzero := (mul_eq_zero.mp hp).resolve_right ht2
  linarith

theorem three_fibers_reduction (a b c : ℕ)
    (ha : a≤5) (hb : b≤3) (hc : c≤3) (hn : 11≤a+b+c) :
    a=5 ∧ b=3 ∧ c=3 := by omega

theorem two_fibers_cannot_eleven (a b : ℕ) (ha : a≤5) (hb : b≤5) :
    a+b≤10 := by omega

end Erdos132.ExceptionalOrbitAnchor

#print axioms Erdos132.ExceptionalOrbitAnchor.rank_one_mixed_impossible
#print axioms Erdos132.ExceptionalOrbitAnchor.rational_coeff_unique
#print axioms Erdos132.ExceptionalOrbitAnchor.rectangle_product
#print axioms Erdos132.ExceptionalOrbitAnchor.rectangle_two_columns
#print axioms Erdos132.ExceptionalOrbitAnchor.three_fibers_reduction
#print axioms Erdos132.ExceptionalOrbitAnchor.two_fibers_cannot_eleven
