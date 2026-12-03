/-!
The new arithmetic portion of partition-contribution parity.
The preceding dependency bodies are preserved verbatim from their pinned sources.
This source remains a candidate until an actual guarded kernel check succeeds.
-/

open scoped BigOperators

namespace A086811Review

/-- The divisor-indexed Möbius exponent, extended by zero off the divisors. -/
noncomputable def mobiusQuotient (d e : ℕ) : ℤ :=
  if e ∣ d then ArithmeticFunction.moebius (d / e) else 0

/-- Multiplication by a new prime reverses every exponent at a part coprime
to that prime. The off-divisor cases are included explicitly. -/
theorem mobiusQuotient_mul_prime {p u e : ℕ}
    (hp : p.Prime) (he : 0 < e) (hpe : ¬ p ∣ e) (hpu : ¬ p ∣ u) :
    mobiusQuotient (p * u) e = -mobiusQuotient u e := by
  have hcop : e.Coprime p := (hp.coprime_iff_not_dvd.mpr hpe).symm
  have hepu : e ∣ p * u ↔ e ∣ u := hcop.dvd_mul_left
  by_cases heu : e ∣ u
  · have hpquot : p.Coprime (u / e) :=
      (hp.coprime_iff_not_dvd.mpr hpu).coprime_div_right heu
    have hquot : p * u / e = p * (u / e) := by
      apply Nat.div_eq_of_eq_mul_right he
      calc
        p * u = p * (e * (u / e)) :=
          congrArg (fun t : ℕ => p * t) (Nat.mul_div_cancel' heu).symm
        _ = e * (p * (u / e)) := by ring
    calc
      mobiusQuotient (p * u) e = ArithmeticFunction.moebius (p * u / e) := by
        simp only [mobiusQuotient, if_pos (hepu.mpr heu)]
      _ = ArithmeticFunction.moebius (p * (u / e)) := by rw [hquot]
      _ = ArithmeticFunction.moebius p * ArithmeticFunction.moebius (u / e) :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpquot.gcd_eq_one
      _ = -ArithmeticFunction.moebius (u / e) := by
        rw [ArithmeticFunction.moebius_apply_prime hp]
        ring
      _ = -mobiusQuotient u e := by simp only [mobiusQuotient, if_pos heu]
  · have henot : ¬ e ∣ p * u := fun h => heu (hepu.mp h)
    simp only [mobiusQuotient, if_neg henot, if_neg heu, neg_zero]

/-- A squared prime in the divisor survives division by a part coprime to
that prime, so the extended Möbius exponent vanishes. -/
theorem mobiusQuotient_eq_zero_of_sq_dvd {p d e : ℕ}
    (hp : p.Prime) (he : 0 < e) (hpe : ¬ p ∣ e) (hpd : p ^ 2 ∣ d) :
    mobiusQuotient d e = 0 := by
  by_cases hed : e ∣ d
  · obtain ⟨k, hdk⟩ := hed
    have he_d : e ∣ d := ⟨k, hdk⟩
    have hquot : d / e = k := Nat.div_eq_of_eq_mul_right he hdk
    have hcop : (p ^ 2).Coprime e :=
      Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr hpe)
    have hp2k : p ^ 2 ∣ k :=
      hcop.dvd_of_dvd_mul_left (by simpa only [hdk] using hpd)
    have hnot : ¬ Squarefree k := by
      intro hsq
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp)
        (by simpa only [pow_two] using hp2k)
    simp only [mobiusQuotient, if_pos he_d, hquot]
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot
  · simp only [mobiusQuotient, if_neg hed]

/-- Every occupied partition of total at least five has an even weighted
divisor contribution when the modulus contains every relevant odd prime.
The prime is chosen for this partition; it need not occur only once in M. -/
theorem partition_contribution_weighted_sum_even
    (M n : ℕ) (J : Finset ℕ) (m : ℕ → ℕ)
    (hM : 0 < M)
    (hparts : ∀ e ∈ J, 0 < e)
    (hmult : ∀ e ∈ J, 0 < m e)
    (hsum : (∑ e ∈ J, e * m e) = n)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      _root_.OMA.Research.A086811.symmetrizedContribution J
        (fun e => mobiusQuotient d e) m) := by
  classical
  let A : ℕ → ℤ := fun d =>
    _root_.OMA.Research.A086811.symmetrizedContribution J
      (fun e => mobiusQuotient d e) m
  have hmass : 5 ≤ ∑ e ∈ J, e * m e := by simpa only [hsum] using hn
  obtain ⟨p, hp, hpodd, hpn, hfree⟩ :=
    exists_odd_prime_not_dvd_parts J (fun e => e * m e)
      (fun e he => Nat.mul_pos (hparts e he) (hmult e he)) hmass
  have hpM : p ∣ M := hprimes p hp hpodd (by simpa only [hsum] using hpn)
  have hp_not : ∀ e ∈ J, ¬ p ∣ e := by
    intro e he hpe
    exact hfree e he (dvd_mul_of_dvd_left hpe (m e))
  have hJne : J ≠ ∅ := by
    intro hJ
    have hn0 : n = 0 := by simpa only [hJ, Finset.sum_empty] using hsum.symm
    omega
  obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hJne
  have hzero : ∀ d ∈ M.divisors, p ^ 2 ∣ d → A d = 0 := by
    intro d hd hpd
    exact _root_.OMA.Research.A086811.symmetrizedContribution_eq_zero
      J (fun e => mobiusQuotient d e) m e0 he0 (hmult e0 he0)
      (mobiusQuotient_eq_zero_of_sq_dvd hp (hparts e0 he0) (hp_not e0 he0) hpd)
  have hpair : ∀ u ∈ M.divisors, ¬ p ∣ u → A (p * u) = A u := by
    intro u hu hpu
    exact _root_.OMA.Research.A086811.symmetrizedContribution_sign_flip
      J (fun e => mobiusQuotient u e) (fun e => mobiusQuotient (p * u) e) m
      (fun e he => mobiusQuotient_mul_prime hp (hparts e he) (hp_not e he) hpu)
  change Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * A d)
  exact weighted_divisor_sum_even M p A hM hp hpodd hpM hzero hpair

end A086811Review
