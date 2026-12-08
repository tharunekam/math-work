import DensityAdmissible

namespace BinaryCofactorDensity

private def initialProduct : Nat → Nat
  | 0 => 1
  | b+1 => initialProduct b * (b+1)

private theorem initialProduct_pos (b : Nat) : 0 < initialProduct b := by
  induction b with
  | zero => decide
  | succ b ih => exact Nat.mul_pos ih (Nat.zero_lt_succ b)

private theorem divides_initialProduct {p : Nat} (hp : 0 < p) (b : Nat) :
    p ≤ b → p ∣ initialProduct b := by
  induction b with
  | zero => omega
  | succ b ih =>
    intro h
    by_cases same : p = b+1
    · subst p
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

/-- For every positive modulus and cutoff there is a larger prime obstruction
coprime to that modulus. Every integer satisfying the divisor condition avoids it. -/
theorem fresh_prime_obstruction (M B : Nat) (hm : 0 < M) :
    ∃ p : Nat, B < p ∧ primeByDivisors p ∧ p.Coprime M ∧ forbiddenResidue p ∧
    ∀ x : Nat, allowedDivisors x → ¬ p ∣ x := by
  let q := M * initialProduct B
  have hq : 0 < q := Nat.mul_pos hm (initialProduct_pos B)
  let x := 8*q-1
  have hx : forbiddenResidue x := by right; dsimp [x]; omega
  have unit : x.gcd q = 1 := by
    let d := x.gcd q
    have hdq : d ∣ q := Nat.gcd_dvd_right x q
    have hdx : d ∣ x := Nat.gcd_dvd_left x q
    have hd8 : d ∣ 8*q := Nat.dvd_mul_left_of_dvd hdq _
    have hd1 := Nat.dvd_sub hd8 hdx
    rw [show 8*q-x = 1 by dsimp [x]; omega] at hd1
    exact Nat.eq_one_of_dvd_one hd1
  obtain ⟨p, hp, _, bad, outside⟩ := forbidden_prime_outside x q hx unit
  have notM : ¬p ∣ M := fun hd => outside (Nat.dvd_mul_right_of_dvd hd _)
  have unitM : p.Coprime M := by
    rcases hp.2 (p.gcd M) (Nat.gcd_dvd_left p M) with hg | hg
    · exact hg
    · have d := Nat.gcd_dvd_right p M
      exact False.elim (notM (hg ▸ d))
  have large : B < p := by
    by_cases hb : B<p
    · exact hb
    · have hpp := hp.1
      have div := divides_initialProduct (p := p) (by omega) B (by omega)
      exact False.elim (outside (Nat.dvd_mul_left_of_dvd div M))
  refine ⟨p,large,hp,unitM,bad,?_⟩
  intro y hy hd
  have good := hy p hd
  unfold forbiddenResidue at bad
  omega

#print axioms fresh_prime_obstruction

end BinaryCofactorDensity
