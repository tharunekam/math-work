import CyclotomicPowerWitness
import Mathlib.Algebra.Polynomial.Roots

namespace Erdos132.CyclotomicPowerWitness

open Polynomial
open scoped Polynomial

section
variable {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]

/-- Eliminate a trace from its tripled trace. Coefficients are written out to
exhibit the degree-five obstruction without a nonzero leading-coefficient assumption. -/
noncomputable def tripled (a b c sa sb sc : F) : F[X] :=
  monomial 6 (b^3-sb) + monomial 5 (3*b^2*a) +
  monomial 4 (3*b^2*c+3*b*a^2-3*b) +
  monomial 3 (a^3+6*a*b*c-3*a-sa) +
  monomial 2 (3*b*c^2+3*a^2*c-3*c) + monomial 1 (3*a*c^2) +
  monomial 0 (c^3-sc)

private theorem tripled_nonzero {a b c sa sb sc : F} (ha : a≠0) (hb : b≠0) :
    tripled a b c sa sb sc ≠ 0 := by
  intro hz
  have e := congrArg (fun p : F[X] => p.coeff 5) hz
  have coeff : (3:F)*b^2*a=0 := by
    simpa [tripled, coeff_monomial] using e
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) ha) coeff

private theorem tripled_degree (a b c sa sb sc : F) :
    (tripled a b c sa sb sc).natDegree ≤ 6 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have neq (k : ℕ) (h : k≤6) : k≠j := by omega
  simp [tripled, coeff_monomial, neq 0 (by decide), neq 1 (by decide),
        neq 2 (by decide), neq 3 (by decide), neq 4 (by decide),
        neq 5 (by decide), neq 6 (by decide),
        Ne.symm (neq 0 (by decide)), Ne.symm (neq 1 (by decide)),
        Ne.symm (neq 2 (by decide)), Ne.symm (neq 3 (by decide)),
        Ne.symm (neq 4 (by decide)), Ne.symm (neq 5 (by decide)),
        Ne.symm (neq 6 (by decide))]

private theorem tripled_eval {a b c sa sb sc x : F} (hx : x≠0) :
    (tripled a b c sa sb sc).eval x =
      ((a+b*x+c*x⁻¹)^3-3*(a+b*x+c*x⁻¹)-
       (sa+sb*x^3+sc*(x^3)⁻¹))*x^3 := by
  simp only [tripled,eval_add,eval_monomial]
  field_simp [hx] <;> ring

/-- A unit exponent three is enough at an even polygon order. In particular
the nonaxial step for a regular fourteen-gon needs no reduction modulo a prime. -/
theorem six_old_hits {n : ℕ} [NeZero n] (σ : F ≃ₐ[ℚ] F)
    (action : ∀ u : F, u^n=1 → σ u=u^3)
    {a b c : F} (ha : a≠0) (hb : b≠0) (S : Finset F)
    (roots : ∀ x∈S, x^n=1)
    (hits : ∀ x∈S, ∃ y : F, y^n=1 ∧ a+b*x+c*x⁻¹=y+y⁻¹) : S.card≤6 := by
  classical
  let P := tripled a b c (σ a) (σ b) (σ c)
  have nonzero : P≠0 := tripled_nonzero ha hb
  have nonzero_root (u : F) (one : u^n=1) : u≠0 := by
    intro h
    rw [h,zero_pow (NeZero.ne n)] at one
    exact zero_ne_one one
  have sub : S⊆P.roots.toFinset := by
    intro x hx
    obtain ⟨y,hy,h⟩ := hits x hx
    have xn := nonzero_root x (roots x hx)
    have yn := nonzero_root y hy
    have hσ := congrArg σ h
    simp only [map_add,map_mul,map_inv₀,action x (roots x hx),action y hy] at hσ
    have tr : y^3+(y^3)⁻¹=(y+y⁻¹)^3-3*(y+y⁻¹) := by field_simp [yn] <;> ring
    rw [tr,←h] at hσ
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots nonzero).mpr
    change (tripled a b c (σ a) (σ b) (σ c)).eval x=0
    rw [tripled_eval xn,←hσ,sub_self,zero_mul]
  calc
    S.card ≤ P.roots.toFinset.card := Finset.card_le_card sub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := P.card_roots'
    _ ≤ 6 := tripled_degree _ _ _ _ _ _

theorem tripled_trace {n : ℕ} [NeZero n] (σ : F ≃ₐ[ℚ] F)
    (action : ∀ x : F, x^n=1 → σ x=x^3) {x : F} (hx : x^n=1) :
    σ (x+x⁻¹)=(x+x⁻¹)^3-3*(x+x⁻¹) := by
  have xn : x≠0 := by
    intro h
    rw [h,zero_pow (NeZero.ne n)] at hx
    exact zero_ne_one hx
  rw [map_add,map_inv₀,action x hx]
  field_simp [xn] <;> ring

/-- A nonconstant affine comparison with nonzero shift has at most three
matched trace values when tripling acts on the underlying roots. -/
theorem three_affine_matches (σ : F ≃ₐ[ℚ] F) {a b : F} (ha : a≠0) (hb : b≠0)
    (S : Finset F)
    (traces : ∀ x∈S, σ x=x^3-3*x ∧ σ (a*x+b)=(a*x+b)^3-3*(a*x+b)) :
    S.card≤3 := by
  classical
  let P : F[X] := monomial 3 (a^3-σ a) + monomial 2 (3*a^2*b) +
    monomial 1 (3*a*b^2-3*a+3*σ a) + monomial 0 (b^3-3*b-σ b)
  have nonzero : P≠0 := by
    intro zero
    have e := congrArg (fun p : F[X] => p.coeff 2) zero
    have ec : (3:F)*a^2*b=0 := by simpa [P,coeff_monomial] using e
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hb) ec
  have degree : P.natDegree≤3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have neq (k : ℕ) (hk : k≤3) : k≠j := by omega
    simp [P,coeff_monomial,neq 0 (by decide),neq 1 (by decide),neq 2 (by decide),
      neq 3 (by decide),Ne.symm (neq 0 (by decide)),Ne.symm (neq 1 (by decide)),
      Ne.symm (neq 2 (by decide)),Ne.symm (neq 3 (by decide))]
  have belongs : S⊆P.roots.toFinset := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := traces x hx
    rw [map_add,map_mul,h₁] at h₂
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots nonzero).mpr
    change P.eval x=0
    simp only [P,eval_add,eval_monomial]
    linear_combination -h₂
  exact (Finset.card_le_card belongs).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans degree))

end

theorem fourteen_old_hits {z : ℂ} (hz : IsPrimitiveRoot z 14)
    {a b c : circleField z} (ha : a≠0) (hb : b≠0) (S : Finset (circleField z))
    (roots : ∀ x∈S, x^14=1)
    (hits : ∀ x∈S, ∃ y : circleField z, y^14=1 ∧ a+b*x+c*x⁻¹=y+y⁻¹) :
    S.card≤6 := by
  obtain ⟨σ,hσ⟩ := physical_power hz (e:=3) (by decide)
  exact six_old_hits σ hσ ha hb S roots hits

#print axioms tripled_trace
#print axioms three_affine_matches
#print axioms six_old_hits
#print axioms fourteen_old_hits

end Erdos132.CyclotomicPowerWitness
