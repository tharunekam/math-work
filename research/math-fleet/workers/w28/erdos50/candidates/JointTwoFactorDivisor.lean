import Mathlib

namespace MathFleet.W28.PrimeRatios

/-- The sparse two-prime part of the joint denominator count reduces to a
nonzero integer divisor. Its signed linear factor determines the first prime. -/
theorem joint_two_factor_divisor :
  ∀ (L A E p r : ℤ), 0 < L → 0 < A → |E| < min L A →
    2 ≤ p → 2 ≤ r → L * (p-1) * (r-1) = A*p*r + E →
    let Q := L-A
    let M := L*A + Q*E
    Q ≠ 0 ∧ 0 < M ∧ (Q*p-L) * (Q*r-L) = M ∧
      (Q*p-L) ∣ M ∧ ∀ p' : ℤ, Q*p-L = Q*p'-L → p=p' := by
  intro L A E p r hL hA hE hp hr heq
  dsimp only
  have absL : |E| < L := lt_of_lt_of_le hE (min_le_left _ _)
  have absA : |E| < A := lt_of_lt_of_le hE (min_le_right _ _)
  have el := abs_lt.mp absL
  have ea := abs_lt.mp absA
  have hQ : L-A ≠ 0 := by
    intro h
    have eqLA : L=A := sub_eq_zero.mp h
    subst A
    have aux : 0 ≤ L*(p+r-2) := mul_nonneg hL.le (by omega)
    nlinarith [el.1]
  have pos : 0 < L*A + (L-A)*E := by
    by_cases ord : A ≤ L
    · have aux : 0 ≤ (L-A)*(E+A) := mul_nonneg (by omega) (by omega)
      nlinarith [mul_pos hA hA]
    · have aux : 0 ≤ (A-L)*(L-E) := mul_nonneg (by omega) (by omega)
      nlinarith [mul_pos hL hL]
  have fac : ((L-A)*p-L) * ((L-A)*r-L) = L*A + (L-A)*E := by
    linear_combination (L-A) * heq
  refine ⟨hQ,pos,fac,⟨(L-A)*r-L,fac.symm⟩,?_⟩
  intro p' eq
  have hz : (L-A)*(p-p')=0 := by linear_combination eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hQ)

end MathFleet.W28.PrimeRatios
