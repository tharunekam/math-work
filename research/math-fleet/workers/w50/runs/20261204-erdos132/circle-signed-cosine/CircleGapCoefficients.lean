import CircleGapQuadratic

namespace Erdos132.CircleGapQuadratic

/-- A nonzero polynomial of degree at most two has at most two distinct
real roots, including constant and pure-quadratic cases. -/
theorem roots_of_coefficients (a b c x y z : ℝ) (nz : ¬(a=0 ∧ b=0 ∧ c=0))
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    x=y ∨ x=z ∨ y=z := by
  by_cases xy : x=y
  · exact Or.inl xy
  by_cases xz : x=z
  · exact Or.inr (Or.inl xz)
  by_cases yz : y=z
  · exact Or.inr (Or.inr yz)
  have one : (x-y)*(a*(x+y)+b)=0 := by linear_combination hx-hy
  have two : (x-z)*(a*(x+z)+b)=0 := by linear_combination hx-hz
  have first := (mul_eq_zero.mp one).resolve_left (sub_ne_zero.mpr xy)
  have second := (mul_eq_zero.mp two).resolve_left (sub_ne_zero.mpr xz)
  have ka : a*(y-z)=0 := by linear_combination first-second
  have az := (mul_eq_zero.mp ka).resolve_right (sub_ne_zero.mpr yz)
  have bz : b=0 := by simpa [az] using first
  have cz : c=0 := by simpa [az,bz] using hx
  exact (nz ⟨az,bz,cz⟩).elim

/-- Different unordered radius pairs may have equal sums of squares
(a=0). Positivity of the half-gap sines and cosines still leaves a
nonzero coefficient unless both cosine laws agree identically. -/
theorem coefficients_nonzero (a b H K : ℝ) (bp : 0<b) (distinct : a≠0 ∨ b≠1)
    (ch : Real.cos H≠0) (sh : Real.sin H≠0)
    (ck : Real.cos K≠0) (sk : Real.sin K≠0) :
    ¬(A b H K=0 ∧ B a b H K=0 ∧ C a b H K=0) := by
  rintro ⟨qa,qb,qc⟩
  have z : a=0 := by
    by_contra nonzero
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nonzero)
      bp.ne') ch) (pow_ne_zero _ sk)) qb
  subst a
  have b1 := distinct.resolve_left (by simp)
  have first : Real.cos H^2*Real.sin K^2-Real.sin H^2*Real.cos K^2=0 :=
    (mul_eq_zero.mp qa).resolve_left (pow_ne_zero _ bp.ne')
  have equal : Real.sin K^2=Real.sin H^2 := by
    linear_combination first - Real.sin K^2*(Real.sin_sq_add_cos_sq H) +
      Real.sin H^2*(Real.sin_sq_add_cos_sq K)
  unfold C at qc
  rw [equal] at qc
  have product : (b-1)*(b+1)*Real.sin H^2*Real.cos K^2=0 := by
    linear_combination qc
  have q := (mul_eq_zero.mp product).resolve_right (pow_ne_zero _ ck)
  have t := (mul_eq_zero.mp q).resolve_right (pow_ne_zero _ sh)
  have result := (mul_eq_zero.mp t).resolve_right (by linarith : b+1≠0)
  exact b1 (by linarith)

end Erdos132.CircleGapQuadratic
#print axioms Erdos132.CircleGapQuadratic.roots_of_coefficients
#print axioms Erdos132.CircleGapQuadratic.coefficients_nonzero
