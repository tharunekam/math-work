/-!
Indexed partition parity with zero multiplicities permitted.
Append after the exact accepted PartitionContributionParity source.
This tail is a new candidate until its guarded kernel check succeeds.
-/

open scoped BigOperators

namespace A086811Review

/-- Multiplicity zero contributes the unit factor in both products, so the
symmetrized contribution depends only on the active indices. -/
theorem symmetrizedContribution_filter_pos {ι : Type*}
    (J : Finset ι) (ν : ι → ℤ) (m : ι → ℕ) :
    _root_.OMA.Research.A086811.symmetrizedContribution J ν m =
      _root_.OMA.Research.A086811.symmetrizedContribution
        (J.filter (fun i => 0 < m i)) ν m := by
  classical
  have hsub : J.filter (fun i => 0 < m i) ⊆ J := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  have hprod : ∀ z : ι → ℤ,
      (∏ i ∈ J.filter (fun i => 0 < m i),
        _root_.OMA.Research.A086811.factorCoeff (z i) (m i)) =
      ∏ i ∈ J, _root_.OMA.Research.A086811.factorCoeff (z i) (m i) := by
    intro z
    apply Finset.prod_subset hsub
    intro i hi hnot
    have hmi : m i = 0 := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero h⟩)
    rw [hmi, _root_.OMA.Research.A086811.factorCoeff_at_zero]
  unfold _root_.OMA.Research.A086811.symmetrizedContribution
  rw [hprod ν, hprod (fun i => -ν i)]

/-- Indexed positive weights may repeat, and their multiplicities may be zero.
Every tuple of total weight at least five has an even weighted divisor
contribution when the modulus contains the relevant odd primes. -/
theorem indexed_partition_contribution_weighted_sum_even {ι : Type*}
    (M n : ℕ) (J : Finset ι) (w m : ι → ℕ)
    (hM : 0 < M)
    (hweights : ∀ i ∈ J, 0 < w i)
    (hsum : (∑ i ∈ J, w i * m i) = n)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      _root_.OMA.Research.A086811.symmetrizedContribution J
        (fun i => mobiusQuotient d (w i)) m) := by
  classical
  let K : Finset ι := J.filter (fun i => 0 < m i)
  have hactive : ∀ i ∈ K, i ∈ J ∧ 0 < m i := by
    intro i hi
    exact Finset.mem_filter.mp hi
  have hKsub : K ⊆ J := fun i hi => (hactive i hi).1
  have hmass_eq : (∑ i ∈ K, w i * m i) = n := by
    calc
      (∑ i ∈ K, w i * m i) = ∑ i ∈ J, w i * m i := by
        apply Finset.sum_subset hKsub
        intro i hi hnot
        have hmi : m i = 0 := by
          by_contra h
          exact hnot (Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero h⟩)
        simp only [hmi, mul_zero]
      _ = n := hsum
  have hmass : 5 ≤ ∑ i ∈ K, w i * m i := by
    simpa only [hmass_eq] using hn
  obtain ⟨p, hp, hpodd, hpn, hfree⟩ :=
    exists_odd_prime_not_dvd_parts K (fun i => w i * m i)
      (fun i hi => Nat.mul_pos (hweights i (hactive i hi).1) (hactive i hi).2)
      hmass
  have hpM : p ∣ M := hprimes p hp hpodd (by simpa only [hmass_eq] using hpn)
  have hp_not : ∀ i ∈ K, ¬ p ∣ w i := by
    intro i hi hpw
    exact hfree i hi (dvd_mul_of_dvd_left hpw (m i))
  have hKne : K ≠ ∅ := by
    intro hK
    have hn0 : n = 0 := by
      simpa only [hK, Finset.sum_empty] using hmass_eq.symm
    omega
  obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hKne
  let A : ℕ → ℤ := fun d =>
    _root_.OMA.Research.A086811.symmetrizedContribution K
      (fun i => mobiusQuotient d (w i)) m
  have hzero : ∀ d ∈ M.divisors, p ^ 2 ∣ d → A d = 0 := by
    intro d hd hpd
    exact _root_.OMA.Research.A086811.symmetrizedContribution_eq_zero
      K (fun i => mobiusQuotient d (w i)) m i0 hi0 (hactive i0 hi0).2
      (mobiusQuotient_eq_zero_of_sq_dvd hp (hweights i0 (hactive i0 hi0).1)
        (hp_not i0 hi0) hpd)
  have hpair : ∀ u ∈ M.divisors, ¬ p ∣ u → A (p * u) = A u := by
    intro u hu hpu
    exact _root_.OMA.Research.A086811.symmetrizedContribution_sign_flip
      K (fun i => mobiusQuotient u (w i))
      (fun i => mobiusQuotient (p * u) (w i)) m
      (fun i hi => mobiusQuotient_mul_prime hp (hweights i (hactive i hi).1)
        (hp_not i hi) hpu)
  have heven : Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * A d) :=
    weighted_divisor_sum_even M p A hM hp hpodd hpM hzero hpair
  have hfull :
      (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
        _root_.OMA.Research.A086811.symmetrizedContribution J
          (fun i => mobiusQuotient d (w i)) m) =
      ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * A d := by
    apply Finset.sum_congr rfl
    intro d hd
    dsimp only [A]
    rw [symmetrizedContribution_filter_pos J (fun i => mobiusQuotient d (w i)) m]
  exact hfull.symm ▸ heven

end A086811Review
