import Mathlib

/-!
Standalone partition-contribution parity candidate.
All embedded dependency bodies retain their immutable source bytes.
Creation-time status comments inside them are historical, not this run's verdict.
See ASSEMBLY.json and INTERFACE.md for identities and exact scope.
-/

/- BEGIN immutable dependency WeightedDivisorParity.lean at 2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f -/

/-!
# The weighted-divisor pairing in the A086811 integrality argument

This file isolates a finite arithmetic lemma. It does not assert the full
cyclotomic coefficient identity or the nonnegativity conjecture. The hypotheses
below are exactly the vanishing and pairing conditions obtained for each
partition in the independently reviewed ordinary integrality proof.
-/

open scoped BigOperators

namespace A086811Review

private theorem prime_mul_dvd {M p u : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (huM : u ∣ M) (hpu : ¬ p ∣ u) : p * u ∣ M := by
  rcases huM with ⟨v, rfl⟩
  have hpv : p ∣ v := (hp.dvd_mul.mp hpM).resolve_left hpu
  rcases hpv with ⟨w, rfl⟩
  exact ⟨w, by ring⟩

/-- Pair the divisors with p-adic exponent zero and one. Terms with exponent
at least two vanish. The identity remains valid when `p ^ 2` divides `M`. -/
theorem weighted_divisor_pairing (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : p.Prime) (hpM : p ∣ M)
    (hzero : ∀ d ∈ M.divisors, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ M.divisors, ¬ p ∣ u → A (p * u) = A u) :
    (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * A d) =
      ((p : ℤ) + 1) *
        ∑ u ∈ M.divisors.filter (fun u => ¬ p ∣ u),
          ((M / (p * u) : ℕ) : ℤ) * A u := by
  classical
  let S := M.divisors.filter (fun u => ¬ p ∣ u)
  let T := S.image (fun u => p * u)
  let f : ℕ → ℤ := fun d => ((M / d : ℕ) : ℤ) * A d
  have hSmem {u : ℕ} (hu : u ∈ S) : u ∈ M.divisors ∧ ¬ p ∣ u :=
    Finset.mem_filter.mp hu
  have hmul {u : ℕ} (hu : u ∈ S) : p * u ∣ M :=
    prime_mul_dvd hp hpM (Nat.dvd_of_mem_divisors (hSmem hu).1) (hSmem hu).2
  have hTsub : T ⊆ M.divisors := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨u, hu, rfl⟩
    exact Nat.mem_divisors.mpr ⟨hmul hu, ne_of_gt hM⟩
  have hdisj : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro d hdS hdT
    rcases Finset.mem_image.mp hdT with ⟨u, hu, rfl⟩
    exact (hSmem hdS).2 ⟨u, rfl⟩
  have hsub : S ∪ T ⊆ M.divisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdS | hdT
    · exact (hSmem hdS).1
    · exact hTsub hdT
  have hcover : (∑ d ∈ S ∪ T, f d) = ∑ d ∈ M.divisors, f d := by
    apply Finset.sum_subset hsub
    intro d hd hnot
    have hpd : p ∣ d := by
      by_contra hnd
      exact hnot (Finset.mem_union_left T (Finset.mem_filter.mpr ⟨hd, hnd⟩))
    rcases hpd with ⟨u, rfl⟩
    have huM : u ∣ M :=
      dvd_trans (Nat.dvd_mul_left u p) (Nat.dvd_of_mem_divisors hd)
    have hpu : p ∣ u := by
      by_contra hnu
      have huS : u ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨huM, ne_of_gt hM⟩, hnu⟩
      exact hnot (Finset.mem_union_right S (Finset.mem_image.mpr ⟨u, huS, rfl⟩))
    have hp2 : p ^ 2 ∣ p * u := by
      rcases hpu with ⟨v, rfl⟩
      exact ⟨v, by ring⟩
    dsimp [f]
    rw [hzero (p * u) hd hp2, mul_zero]
  have hsumT : (∑ d ∈ T, f d) = ∑ u ∈ S, f (p * u) := by
    apply Finset.sum_image
    intro u hu v hv huv
    exact Nat.eq_of_mul_eq_mul_left hp.pos huv
  have hquot {u : ℕ} (hu : u ∈ S) : M / u = p * (M / (p * u)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors (hSmem hu).1)
    calc
      u * (M / u) = M := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (hSmem hu).1)
      _ = (p * u) * (M / (p * u)) := (Nat.mul_div_cancel' (hmul hu)).symm
      _ = u * (p * (M / (p * u))) := by ring
  calc
    (∑ d ∈ M.divisors, f d) = ∑ d ∈ S ∪ T, f d := hcover.symm
    _ = (∑ d ∈ S, f d) + ∑ d ∈ T, f d := Finset.sum_union hdisj
    _ = ∑ u ∈ S, (f u + f (p * u)) := by
      rw [hsumT, Finset.sum_add_distrib]
    _ = ∑ u ∈ S, (((p : ℤ) + 1) * (((M / (p * u) : ℕ) : ℤ) * A u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      change ((M / u : ℕ) : ℤ) * A u + ((M / (p * u) : ℕ) : ℤ) * A (p * u) =
        ((p : ℤ) + 1) * (((M / (p * u) : ℕ) : ℤ) * A u)
      rw [hpair u (hSmem hu).1 (hSmem hu).2, hquot hu]
      push_cast
      ring
    _ = ((p : ℤ) + 1) * ∑ u ∈ S, ((M / (p * u) : ℕ) : ℤ) * A u := by
      rw [Finset.mul_sum]

/-- An odd missing prime makes the complete weighted divisor sum even. -/
theorem weighted_divisor_sum_even (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : p.Prime) (hpodd : Odd p) (hpM : p ∣ M)
    (hzero : ∀ d ∈ M.divisors, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ M.divisors, ¬ p ∣ u → A (p * u) = A u) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * A d) := by
  rw [weighted_divisor_pairing M p A hM hp hpM hzero hpair]
  exact ((hpodd.natCast : Odd (p : ℤ)).add_one).mul_right _

end A086811Review
/- END immutable dependency WeightedDivisorParity.lean -/

/- BEGIN immutable dependency MissingOddPrime.lean at d06251525cb5d593b7674485f152f2745f2ec46b -/

/-!
The missing-prime combinatorial lemma used in the A086811 integrality proof.
This independent draft is not yet kernel verified or part of a catalog proof.
-/

open scoped BigOperators

namespace A086811Review

def oddPrimesUpTo (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

theorem sum_odd_primes_gt : ∀ n : ℕ, 5 ≤ n → n < ∑ p ∈ oddPrimesUpTo n, p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 10
    · interval_cases n <;> decide
    · let m := n / 2
      have hm : 5 ≤ m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hhalf : n ≤ 2 * m + 1 := by dsimp [m]; omega
      have htwice : 2 * m ≤ n := by dsimp [m]; omega
      have hsum := ih m hmn hm
      obtain ⟨p, hp, hmp, hpm⟩ := Nat.bertrand m (by omega)
      have hpn : p ≤ n := hpm.trans htwice
      have hp2 : p ≠ 2 := by omega
      have hpnot : p ∉ oddPrimesUpTo m := by
        intro hmem
        have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        omega
      have hsub : insert p (oddPrimesUpTo m) ⊆ oddPrimesUpTo n := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2⟩
        · rcases Finset.mem_filter.mp hq with ⟨hqrange, hqprime⟩
          have hqm := Finset.mem_range.mp hqrange
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqprime⟩
      have hle : (∑ q ∈ insert p (oddPrimesUpTo m), q) ≤
          ∑ q ∈ oddPrimesUpTo n, q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
      rw [Finset.sum_insert hpnot] at hle
      omega

private theorem sum_le_prod_of_two_le (S : Finset ℕ) :
    (∀ p ∈ S, 2 ≤ p) → (∑ p ∈ S, p) ≤ ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro h
    have ha2 : 2 ≤ a := h a (Finset.mem_insert_self a S)
    have hS : ∀ p ∈ S, 2 ≤ p := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have hsum := ih hS
    by_cases hempty : S = ∅
    · subst S
      simp
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hb2 := hS b hb
      have hbsum : b ≤ ∑ p ∈ S, p :=
        Finset.single_le_sum (fun p _ => Nat.zero_le p) hb
      have hsum2 : 2 ≤ ∑ p ∈ S, p := le_trans hb2 hbsum
      have ha1 : 1 ≤ a := by omega
      have ha_mul_sum : a ≤ (a - 1) * (∑ p ∈ S, p) := by
        calc
          a ≤ (a - 1) * 2 := by omega
          _ ≤ (a - 1) * (∑ p ∈ S, p) := Nat.mul_le_mul_left (a - 1) hsum2
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      calc
        a + (∑ p ∈ S, p) ≤ (a - 1) * (∑ p ∈ S, p) + (∑ p ∈ S, p) :=
          Nat.add_le_add_right ha_mul_sum _
        _ = ((a - 1) + 1) * (∑ p ∈ S, p) := by ring
        _ = a * (∑ p ∈ S, p) := by rw [Nat.sub_add_cancel ha1]
        _ ≤ a * (∏ p ∈ S, p) := Nat.mul_le_mul_left a hsum

private theorem prod_distinct_primes_dvd (S : Finset ℕ) (a : ℕ) :
    (∀ p ∈ S, p.Prime ∧ p ∣ a) → (∏ p ∈ S, p) ∣ a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    intro h
    have hp := h p (Finset.mem_insert_self p S)
    have hs : ∀ q ∈ S, q.Prime ∧ q ∣ a := fun q hq => h q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply hp.1.coprime_iff_not_dvd.mpr
      intro hpq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 (hs q hq).1).mp hpq
      exact hpS (heq.symm ▸ hq)
    rw [Finset.prod_insert hpS]
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hs)

theorem sum_distinct_prime_divisors_le (S : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ a) : (∑ p ∈ S, p) ≤ a := by
  exact (sum_le_prod_of_two_le S (fun p hp => (hS p hp).1.two_le)).trans
    (Nat.le_of_dvd ha (prod_distinct_primes_dvd S a hS))

/-- A positive finite family with total at least five misses an odd prime no
larger than its total. Repeated part values are allowed through distinct indices. -/
theorem exists_odd_prime_not_dvd_parts {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < a i) (hn : 5 ≤ ∑ i ∈ s, a i) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ (∑ i ∈ s, a i) ∧
      ∀ i ∈ s, ¬ p ∣ a i := by
  classical
  let n := ∑ i ∈ s, a i
  let P := oddPrimesUpTo n
  have hgt : n < ∑ p ∈ P, p := sum_odd_primes_gt n hn
  have hmissing : ∃ p ∈ P, ∀ i ∈ s, ¬ p ∣ a i := by
    by_contra hnone
    have hcovered : ∀ p ∈ P, ∃ i ∈ s, p ∣ a i := by
      intro p hp
      by_contra hno
      apply hnone
      refine ⟨p, hp, ?_⟩
      intro i hi hpi
      exact hno ⟨i, hi, hpi⟩
    have hcol : ∀ p ∈ P, p ≤ ∑ i ∈ s, if p ∣ a i then p else 0 := by
      intro p hp
      obtain ⟨i, hi, hpi⟩ := hcovered p hp
      have hle : (if p ∣ a i then p else 0) ≤
          ∑ j ∈ s, if p ∣ a j then p else 0 :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (if p ∣ a j then p else 0)) hi
      simpa [hpi] using hle
    have hrow : ∀ i ∈ s, (∑ p ∈ P, if p ∣ a i then p else 0) ≤ a i := by
      intro i hi
      rw [← Finset.sum_filter]
      apply sum_distinct_prime_divisors_le _ _ (hpos i hi)
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpi⟩
      exact ⟨(Finset.mem_filter.mp hpP).2.1, hpi⟩
    have hbound : (∑ p ∈ P, p) ≤ n := by
      calc
        (∑ p ∈ P, p) ≤ ∑ p ∈ P, ∑ i ∈ s, if p ∣ a i then p else 0 :=
          Finset.sum_le_sum hcol
        _ = ∑ i ∈ s, ∑ p ∈ P, if p ∣ a i then p else 0 := Finset.sum_comm
        _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum hrow
    omega
  obtain ⟨p, hpP, hfree⟩ := hmissing
  rcases Finset.mem_filter.mp hpP with ⟨hprange, hpprime, hp2⟩
  have hpn : p ≤ n := by have := Finset.mem_range.mp hprange; omega
  exact ⟨p, hpprime, hpprime.odd_of_ne_two hp2, hpn, hfree⟩

end A086811Review
/- END immutable dependency MissingOddPrime.lean -/

/- BEGIN immutable dependency ParityPairing.lean at 0645beacff0bcb7bdd1b0f75597edfd59225ac83 -/

/-!
# Finite parity pairing for the A086811 research attempt

Status: uncompiled research draft. No Lean executable or Mathlib cache was available
to the author of this draft. These generic lemmas do not establish the A086811
integrality assertion, and do not address its nonnegativity assertion.

The caller must supply the finite pairing, the parity of paired weights, and the
coefficient congruence. The useful specialization has `f d = w d * c d`, with
`w d = M / d` and `c d` an integer cyclotomic coefficient sum.
-/

open scoped BigOperators

namespace OMA.Research.A086811

/-- Algebra behind the proposed truncated cyclotomic identity. In any commutative
semiring, if `Q` and `U` are inverses of `P`, and `V` is an inverse of `Q`, then
the two coefficient-pair representatives `P + U` and `Q + V` agree.

Applying this to a polynomial quotient still requires proving the three product
identities in that quotient and extracting the desired coefficient equality. -/
theorem reciprocal_pair_sum_eq {R : Type*} [CommSemiring R]
    (P Q U V : R) (hPQ : P * Q = 1) (hPU : P * U = 1)
    (hQV : Q * V = 1) : P + U = Q + V := by
  have hQU : Q = U := by
    calc
      Q = Q * (P * U) := by rw [hPU]; simp
      _ = (P * Q) * U := by ring
      _ = U := by rw [hPQ]; simp
  have hPV : P = V := by
    calc
      P = P * (Q * V) := by rw [hQV]; simp
      _ = (P * Q) * V := by ring
      _ = V := by rw [hPQ]; simp
  rw [hQU, hPV]
  exact add_comm _ _

/-- A finite sum of integers divisible by two is divisible by two. -/
theorem two_dvd_finset_sum {α : Type*} (s : Finset α) (f : α → ℤ)
    (h : ∀ a ∈ s, (2 : ℤ) ∣ f a) :
    (2 : ℤ) ∣ ∑ a ∈ s, f a := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp
  | @insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact dvd_add (h a (Finset.mem_insert_self a s))
        (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- If weights sum to an even number and coefficients agree modulo two, the
weighted pair contributes an even integer. Exact coefficient equality is sufficient. -/
theorem two_dvd_weighted_pair (w₁ w₂ c₁ c₂ : ℤ)
    (hw : (2 : ℤ) ∣ w₁ + w₂) (hc : (2 : ℤ) ∣ c₂ - c₁) :
    (2 : ℤ) ∣ w₁ * c₁ + w₂ * c₂ := by
  obtain ⟨u, hu⟩ := hw
  obtain ⟨v, hv⟩ := hc
  refine ⟨u * c₁ + w₂ * v, ?_⟩
  calc
    w₁ * c₁ + w₂ * c₂ = (w₁ + w₂) * c₁ + w₂ * (c₂ - c₁) := by ring
    _ = (2 * u) * c₁ + w₂ * (2 * v) := by rw [hu, hv]
    _ = 2 * (u * c₁ + w₂ * v) := by ring

/-- A sum over disjoint paired finite sets is even when each pair sums to an
even integer. `reps` contains one representative of each pair. -/
theorem two_dvd_paired_sum {α : Type*} [DecidableEq α]
    (reps : Finset α) (τ : α → α) (f : α → ℤ)
    (hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b)
    (hdisjoint : Disjoint reps (reps.image τ))
    (hpair : ∀ a ∈ reps, (2 : ℤ) ∣ f a + f (τ a)) :
    (2 : ℤ) ∣ ∑ a ∈ reps ∪ reps.image τ, f a := by
  have himage :
      (∑ a ∈ reps.image τ, f a) = ∑ a ∈ reps, f (τ a) := by
    apply Finset.sum_image
    exact hinj
  rw [Finset.sum_union hdisjoint, himage, ← Finset.sum_add_distrib]
  exact two_dvd_finset_sum reps (fun a => f a + f (τ a)) hpair

/-- Algebraic endpoint of the proposed divisor argument.

The unpaired remainder has even weights. All other indices are partitioned into
disjoint pairs. Each pair has weights with even sum and coefficients congruent
modulo two. The entire weighted sum is therefore even.

This is a conditional finite-sum theorem. In the A086811 application, the divisor
partition and cyclotomic coefficient congruence remain separate obligations. -/
theorem two_dvd_weighted_sum_of_pairing {α : Type*} [DecidableEq α]
    (s rest reps : Finset α) (τ : α → α) (w c : α → ℤ)
    (hcover : s = rest ∪ (reps ∪ reps.image τ))
    (hrest_disjoint : Disjoint rest (reps ∪ reps.image τ))
    (hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b)
    (hpair_disjoint : Disjoint reps (reps.image τ))
    (heven : ∀ a ∈ rest, (2 : ℤ) ∣ w a)
    (hweights : ∀ a ∈ reps, (2 : ℤ) ∣ w a + w (τ a))
    (hcoeffs : ∀ a ∈ reps, (2 : ℤ) ∣ c (τ a) - c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a := by
  have hleft : (2 : ℤ) ∣ ∑ a ∈ rest, w a * c a := by
    apply two_dvd_finset_sum
    intro a ha
    obtain ⟨k, hk⟩ := heven a ha
    refine ⟨k * c a, ?_⟩
    rw [hk]
    ring
  have hright : (2 : ℤ) ∣ ∑ a ∈ reps ∪ reps.image τ, w a * c a := by
    apply two_dvd_paired_sum reps τ (fun a => w a * c a) hinj hpair_disjoint
    intro a ha
    exact two_dvd_weighted_pair (w a) (w (τ a)) (c a) (c (τ a))
      (hweights a ha) (hcoeffs a ha)
  rw [hcover, Finset.sum_union hrest_disjoint]
  exact dvd_add hleft hright

/-- Once twice a rational is an even integer, that rational is an integer. -/
theorem exists_int_of_two_mul_eq_even {b : ℚ} {N : ℤ}
    (hb : 2 * b = (N : ℚ)) (hN : (2 : ℤ) ∣ N) :
    ∃ z : ℤ, b = (z : ℚ) := by
  obtain ⟨z, hz⟩ := hN
  refine ⟨z, ?_⟩
  rw [hz] at hb
  push_cast at hb
  linarith

end OMA.Research.A086811
/- END immutable dependency ParityPairing.lean -/

/- BEGIN immutable dependency PartitionAlgebra.lean at 0645beacff0bcb7bdd1b0f75597edfd59225ac83 -/

/-!
# Algebra of the symmetrized partition contribution

This file implements the finite algebra used in the uniform A086811 integrality
argument. It does not establish the cyclotomic coefficient expansion, construct
the partition-dependent divisor involution, or prove the parent conjecture.

The table below is the coefficient of `(1 - X)^z` for the three exponents
`z = -1, 0, 1`. Values at other exponents are deliberately unspecified by any
mathematical claim. This explicit table avoids depending on a convention for
generalized binomial coefficients.

Status at authoring: not yet run through Lean.
-/

open scoped BigOperators

namespace OMA.Research.A086811

/-- The coefficient table needed for Möbius exponents `-1`, `0`, and `1`. -/
def factorCoeff (z : ℤ) (k : ℕ) : ℤ :=
  if k = 0 then 1
  else if z = -1 then 1
  else if z = 1 ∧ k = 1 then -1
  else 0

theorem factorCoeff_at_zero (z : ℤ) : factorCoeff z 0 = 1 := by
  simp [factorCoeff]

theorem factorCoeff_neg_one (k : ℕ) : factorCoeff (-1) k = 1 := by
  by_cases hk : k = 0 <;> simp [factorCoeff, hk]

theorem factorCoeff_zero_of_pos (k : ℕ) (hk : 0 < k) :
    factorCoeff 0 k = 0 := by
  simp [factorCoeff, Nat.ne_of_gt hk]

theorem factorCoeff_one_at_one : factorCoeff 1 1 = -1 := by
  norm_num [factorCoeff]

theorem factorCoeff_one_of_two_le (k : ℕ) (hk : 2 ≤ k) :
    factorCoeff 1 k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [factorCoeff, hk0, hk1]

/-- The two terms are the contributions of a partition to a product and its
reciprocal. Here `ν` is the exponent function and `m` gives multiplicities. -/
def symmetrizedContribution {ι : Type*} (J : Finset ι)
    (ν : ι → ℤ) (m : ι → ℕ) : ℤ :=
  (∏ j ∈ J, factorCoeff (ν j) (m j)) +
    ∏ j ∈ J, factorCoeff (-ν j) (m j)

/-- Negating every relevant exponent interchanges the two products exactly over
the integers. This is stronger than congruence modulo two. -/
theorem symmetrizedContribution_sign_flip {ι : Type*} (J : Finset ι)
    (ν ν' : ι → ℤ) (m : ι → ℕ)
    (hflip : ∀ j ∈ J, ν' j = -ν j) :
    symmetrizedContribution J ν' m = symmetrizedContribution J ν m := by
  have hp :
      (∏ j ∈ J, factorCoeff (ν' j) (m j)) =
        ∏ j ∈ J, factorCoeff (-ν j) (m j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hflip j hj]
  have hn :
      (∏ j ∈ J, factorCoeff (-ν' j) (m j)) =
        ∏ j ∈ J, factorCoeff (ν j) (m j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hflip j hj]
    simp
  unfold symmetrizedContribution
  rw [hp, hn]
  exact add_comm _ _

/-- A zero exponent at a part occurring with positive multiplicity annihilates
both products. This justifies dropping inadmissible divisors in the partition sum. -/
theorem symmetrizedContribution_eq_zero {ι : Type*} (J : Finset ι)
    (ν : ι → ℤ) (m : ι → ℕ) (j : ι) (hj : j ∈ J)
    (hm : 0 < m j) (hν : ν j = 0) :
    symmetrizedContribution J ν m = 0 := by
  have hp : (∏ k ∈ J, factorCoeff (ν k) (m k)) = 0 := by
    apply Finset.prod_eq_zero hj
    rw [hν]
    exact factorCoeff_zero_of_pos (m j) hm
  have hn : (∏ k ∈ J, factorCoeff (-ν k) (m k)) = 0 := by
    apply Finset.prod_eq_zero hj
    rw [hν, neg_zero]
    exact factorCoeff_zero_of_pos (m j) hm
  simp [symmetrizedContribution, hp, hn]

/-- A partition-specific sign-reversing divisor pairing makes its total
symmetrized contribution even. The remainder vanishes by the preceding theorem.

The arithmetic construction of `rest`, `reps`, and `τ` is not assumed proved:
the required partition and pointwise exponent reversal appear explicitly below. -/
theorem two_dvd_sum_of_sign_pairs {α ι : Type*} [DecidableEq α]
    (D rest reps : Finset α) (τ : α → α) (J : Finset ι)
    (ν : α → ι → ℤ) (m : ι → ℕ)
    (hcover : D = rest ∪ (reps ∪ reps.image τ))
    (hrest_disjoint : Disjoint rest (reps ∪ reps.image τ))
    (hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b)
    (hpair_disjoint : Disjoint reps (reps.image τ))
    (hrest : ∀ d ∈ rest, ∃ j ∈ J, 0 < m j ∧ ν d j = 0)
    (hflip : ∀ d ∈ reps, ∀ j ∈ J, ν (τ d) j = -ν d j) :
    (2 : ℤ) ∣ ∑ d ∈ D, symmetrizedContribution J (ν d) m := by
  have hzero : (∑ d ∈ rest, symmetrizedContribution J (ν d) m) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨j, hj, hm, hν⟩ := hrest d hd
    exact symmetrizedContribution_eq_zero J (ν d) m j hj hm hν
  rw [hcover, Finset.sum_union hrest_disjoint, hzero, zero_add]
  apply two_dvd_paired_sum reps τ
    (fun d => symmetrizedContribution J (ν d) m) hinj hpair_disjoint
  intro d hd
  have heq := symmetrizedContribution_sign_flip J (ν d) (ν (τ d)) m (hflip d hd)
  rw [heq]
  refine ⟨symmetrizedContribution J (ν d) m, ?_⟩
  ring

/-- Once the coefficient expansion and the parity of each partition's divisor
sum are available, swapping the two finite sums completes this part of the proof. -/
theorem two_dvd_sum_of_partition_expansion {α Λ : Type*}
    (D : Finset α) (partitions : Finset Λ) (c : α → ℤ) (F : α → Λ → ℤ)
    (hexpand : ∀ d ∈ D, c d = ∑ l ∈ partitions, F d l)
    (hpartition : ∀ l ∈ partitions, (2 : ℤ) ∣ ∑ d ∈ D, F d l) :
    (2 : ℤ) ∣ ∑ d ∈ D, c d := by
  have hsum : (∑ d ∈ D, c d) = ∑ d ∈ D, ∑ l ∈ partitions, F d l := by
    apply Finset.sum_congr rfl
    exact hexpand
  rw [hsum, Finset.sum_comm]
  exact two_dvd_finset_sum partitions (fun l => ∑ d ∈ D, F d l) hpartition

end OMA.Research.A086811
/- END immutable dependency PartitionAlgebra.lean -/

/- BEGIN new partition-contribution arithmetic -/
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

/- BEGIN exact component FiniteCoefficientExpansion.lean -/

/-!
Finite coefficient extraction for products of bounded monomial sums.
Project: tharunekam/open-math-agents. This is a standalone generic algebra
component of the A086811 partition expansion, not the cyclotomic identity or
a claim of full integrality. Native compiler verification is pending.
-/

open scoped BigOperators

namespace A086811Review

private theorem prod_monomial_over_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℕ) (a : ι → ℤ) :
    (∏ i ∈ s, Polynomial.monomial (w i) (a i)) =
      Polynomial.monomial (∑ i ∈ s, w i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.monomial_zero_one]
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih,
        Polynomial.monomial_mul_monomial]

/-- Expanding a finite product and extracting one coefficient gives exactly
the multiplicity tuples with the specified total weighted degree. -/
theorem coeff_prod_finite_monomial_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K n : ℕ) (w : ι → ℕ) (c : ι → Fin (K + 1) → ℤ) :
    (∏ i : ι, ∑ k : Fin (K + 1),
      Polynomial.monomial (w i * (k : ℕ)) (c i k)).coeff n =
    ∑ m : ι → Fin (K + 1),
      if (∑ i : ι, w i * (m i : ℕ)) = n then ∏ i : ι, c i (m i) else 0 := by
  classical
  rw [Fintype.prod_sum]
  change (Polynomial.lcoeff ℤ n)
      (∑ m : ι → Fin (K + 1),
        ∏ i : ι, Polynomial.monomial (w i * (m i : ℕ)) (c i (m i))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  change (∏ i : ι, Polynomial.monomial (w i * (m i : ℕ)) (c i (m i))).coeff n = _
  rw [prod_monomial_over_finset]
  exact Polynomial.coeff_monomial

/-- The coefficient of two such products is the sum of their paired
partition contributions, with the same explicit degree constraint. -/
theorem coeff_symmetrized_finite_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K n : ℕ) (w : ι → ℕ) (c₁ c₂ : ι → Fin (K + 1) → ℤ) :
    ((∏ i : ι, ∑ k : Fin (K + 1),
        Polynomial.monomial (w i * (k : ℕ)) (c₁ i k)) +
      (∏ i : ι, ∑ k : Fin (K + 1),
        Polynomial.monomial (w i * (k : ℕ)) (c₂ i k))).coeff n =
    ∑ m : ι → Fin (K + 1),
      if (∑ i : ι, w i * (m i : ℕ)) = n then
        (∏ i : ι, c₁ i (m i)) + (∏ i : ι, c₂ i (m i)) else 0 := by
  classical
  rw [Polynomial.coeff_add, coeff_prod_finite_monomial_sum,
    coeff_prod_finite_monomial_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : (∑ i : ι, w i * (m i : ℕ)) = n <;> simp [h]

end A086811Review

/- BEGIN exact component IndexedPartitionTail.lean -/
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

/- BEGIN exact component FiniteProductParityTail.lean -/
/-!
Finite polynomial parity from the exact finite coefficient grid and indexed
partition parity. Append after both dependency sources and IndexedPartitionTail.
This is not yet the cyclotomic coefficient identity or full A086811 integrality.
-/

open scoped BigOperators

namespace A086811Review

/-- The degree-n coefficient of the finite pair of products has an even
weighted divisor sum. Each product uses weights 1 through n and multiplicities
0 through n, exactly as in the bounded coefficient grid. -/
theorem finite_product_coefficient_weighted_sum_even
    (M n : ℕ)
    (hM : 0 < M)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((∏ i : Fin n, ∑ k : Fin (n + 1),
          Polynomial.monomial (((i : ℕ) + 1) * (k : ℕ))
            (_root_.OMA.Research.A086811.factorCoeff
              (mobiusQuotient d ((i : ℕ) + 1)) (k : ℕ))) +
        (∏ i : Fin n, ∑ k : Fin (n + 1),
          Polynomial.monomial (((i : ℕ) + 1) * (k : ℕ))
            (_root_.OMA.Research.A086811.factorCoeff
              (-mobiusQuotient d ((i : ℕ) + 1)) (k : ℕ)))).coeff n) := by
  classical
  let F : ℕ → (Fin n → Fin (n + 1)) → ℤ := fun d m =>
    if (∑ i : Fin n, ((i : ℕ) + 1) * (m i : ℕ)) = n then
      ((M / d : ℕ) : ℤ) *
        _root_.OMA.Research.A086811.symmetrizedContribution Finset.univ
          (fun i : Fin n => mobiusQuotient d ((i : ℕ) + 1))
          (fun i => (m i : ℕ))
    else 0
  apply even_iff_two_dvd.mpr
  refine _root_.OMA.Research.A086811.two_dvd_sum_of_partition_expansion
    M.divisors (Finset.univ : Finset (Fin n → Fin (n + 1))) _ F ?_ ?_
  · intro d hd
    rw [coeff_symmetrized_finite_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hdegree : (∑ i : Fin n, ((i : ℕ) + 1) * (m i : ℕ)) = n
    · simp only [F, if_pos hdegree,
        _root_.OMA.Research.A086811.symmetrizedContribution]
    · simp only [F, if_neg hdegree, mul_zero]
  · intro m hm
    by_cases hdegree : (∑ i : Fin n, ((i : ℕ) + 1) * (m i : ℕ)) = n
    · have heven := indexed_partition_contribution_weighted_sum_even
        M n (Finset.univ : Finset (Fin n))
        (fun i => (i : ℕ) + 1) (fun i => (m i : ℕ)) hM
        (fun i _ => Nat.succ_pos (i : ℕ)) hdegree hn hprimes
      simpa only [F, if_pos hdegree] using (even_iff_two_dvd.mp heven)
    · simp only [F, if_neg hdegree, Finset.sum_const_zero, dvd_zero]

end A086811Review

/- BEGIN exact component NormalizedCyclotomicUnits.lean -/

/-!
# Normalized cyclotomic polynomials as a Möbius product of power-series units

Project: tharunekam/open-math-agents only.

This is the exact, untruncated identity needed by the all-index integrality
coefficient bridge. It normalizes the first cyclotomic polynomial to `1 - X`,
constructs actual units over `PowerSeries ℤ`, and applies Mathlib's existing
multiplicative Möbius inversion. It makes no coefficient-grid parity,
nonnegativity, full-target, or native-verification claim.

At authoring this source is a candidate pending the pinned Lean/Mathlib run.
-/

open scoped BigOperators

noncomputable section

namespace A086811Review

/-- Constant-one normalization; the only changed index is one. -/
def normalizedCyclotomic (d : ℕ) : Polynomial ℤ :=
  if d = 1 then 1 - Polynomial.X else Polynomial.cyclotomic d ℤ

@[simp]
theorem normalizedCyclotomic_coeff_zero (d : ℕ) :
    (normalizedCyclotomic d).coeff 0 = 1 := by
  by_cases hd1 : d = 1
  · simp [normalizedCyclotomic, hd1]
  by_cases hd0 : d = 0
  · simp [normalizedCyclotomic, hd0]
  have hd : 1 < d := by omega
  simpa only [normalizedCyclotomic, if_neg hd1] using
    Polynomial.cyclotomic_coeff_zero ℤ hd

/-- A power series with constant coefficient one, packaged as an actual unit.
The inverse is Mathlib's integral `invOfUnit`, so no coefficient-field change
or choice of a fraction-field embedding is needed. -/
def unitOfConstantOne (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f = 1) : (PowerSeries ℤ)ˣ where
  val := f
  inv := f.invOfUnit 1
  val_inv := PowerSeries.mul_invOfUnit f 1 (by simpa using hf)
  inv_val := PowerSeries.invOfUnit_mul f 1 (by simpa using hf)

@[simp]
theorem unitOfConstantOne_coe (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f = 1) :
    (unitOfConstantOne f hf : PowerSeries ℤ) = f := rfl

/-- The constant-one cyclotomic normalization as a unit. -/
def normalizedCyclotomicUnit (d : ℕ) : (PowerSeries ℤ)ˣ :=
  unitOfConstantOne (normalizedCyclotomic d : PowerSeries ℤ)
    (by simpa using normalizedCyclotomic_coeff_zero d)

@[simp]
theorem normalizedCyclotomicUnit_coe (d : ℕ) :
    (normalizedCyclotomicUnit d : PowerSeries ℤ) =
      (normalizedCyclotomic d : PowerSeries ℤ) := rfl

/-- The index-zero value is one only to make the unit-valued sequence total.
Every divisor used by the theorems below is positive. -/
def oneSubPowPolynomial (e : ℕ) : Polynomial ℤ :=
  if e = 0 then 1 else 1 - Polynomial.X ^ e

@[simp]
theorem oneSubPowPolynomial_coeff_zero (e : ℕ) :
    (oneSubPowPolynomial e).coeff 0 = 1 := by
  by_cases he : e = 0
  · simp [oneSubPowPolynomial, he]
  · simp [oneSubPowPolynomial, he, Ne.symm he]

/-- The unit with value `1 - X^e` at positive indices. -/
def oneSubPowUnit (e : ℕ) : (PowerSeries ℤ)ˣ :=
  unitOfConstantOne (oneSubPowPolynomial e : PowerSeries ℤ)
    (by simpa using oneSubPowPolynomial_coeff_zero e)

@[simp]
theorem oneSubPowUnit_coe_of_pos {e : ℕ} (he : 0 < e) :
    (oneSubPowUnit e : PowerSeries ℤ) = 1 - PowerSeries.X ^ e := by
  simp [oneSubPowUnit, oneSubPowPolynomial, Nat.ne_of_gt he]

/-- The normalized cyclotomic divisor product is `1 - X^d`, including `d=1`.
The sign correction is made exactly once, at the divisor one. -/
theorem normalizedCyclotomic_prod (d : ℕ) (hd : 0 < d) :
    (∏ e ∈ d.divisors, normalizedCyclotomic e) =
      1 - Polynomial.X ^ d := by
  classical
  have hmem : 1 ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd d, Nat.ne_of_gt hd⟩
  let R : Polynomial ℤ := ∏ e ∈ d.divisors.erase 1, Polynomial.cyclotomic e ℤ
  have hrest :
      (∏ e ∈ d.divisors.erase 1, normalizedCyclotomic e) = R := by
    apply Finset.prod_congr rfl
    intro e he
    have he1 : e ≠ 1 := (Finset.mem_erase.mp he).1
    simp only [normalizedCyclotomic, if_neg he1]
  have hnorm :
      (∏ e ∈ d.divisors, normalizedCyclotomic e) =
        (1 - Polynomial.X) * R := by
    calc
      (∏ e ∈ d.divisors, normalizedCyclotomic e) =
          normalizedCyclotomic 1 *
            (∏ e ∈ d.divisors.erase 1, normalizedCyclotomic e) :=
        (Finset.mul_prod_erase d.divisors normalizedCyclotomic hmem).symm
      _ = (1 - Polynomial.X) * R := by
        rw [hrest]
        simp [normalizedCyclotomic]
  have hcycl :
      ((Polynomial.X : Polynomial ℤ) - 1) * R =
        (Polynomial.X : Polynomial ℤ) ^ d - 1 := by
    have hsplit := Finset.mul_prod_erase d.divisors
      (fun e : ℕ => Polynomial.cyclotomic e ℤ) hmem
    rw [Polynomial.cyclotomic_one] at hsplit
    exact hsplit.trans (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
  calc
    (∏ e ∈ d.divisors, normalizedCyclotomic e) =
        (1 - Polynomial.X) * R := hnorm
    _ = -((Polynomial.X - 1) * R) := by rw [← neg_mul, neg_sub]
    _ = -(Polynomial.X ^ d - 1) := congrArg Neg.neg hcycl
    _ = 1 - Polynomial.X ^ d := neg_sub _ _

private theorem normalizedCyclotomicUnit_prod_coe (s : Finset ℕ) :
    (((∏ e ∈ s, normalizedCyclotomicUnit e) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (((∏ e ∈ s, normalizedCyclotomic e) : Polynomial ℤ) : PowerSeries ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
      simp only [Finset.prod_insert he, Units.val_mul,
        normalizedCyclotomicUnit_coe, Polynomial.coe_mul, ih]

/-- The divisor product identity in the commutative group of actual units. -/
theorem normalizedCyclotomicUnit_prod (d : ℕ) (hd : 0 < d) :
    (∏ e ∈ d.divisors, normalizedCyclotomicUnit e) = oneSubPowUnit d := by
  apply Units.ext
  rw [normalizedCyclotomicUnit_prod_coe, normalizedCyclotomic_prod d hd,
    oneSubPowUnit_coe_of_pos hd]
  simp

/-- Exact Möbius inversion, with exponents in `ℤ` and products in the unit
group. This is the untruncated cyclotomic identity needed by the coefficient
bridge; no reciprocal identity is postulated as a hypothesis. -/
theorem normalizedCyclotomicUnit_eq_moebius_product (d : ℕ) (hd : 0 < d) :
    normalizedCyclotomicUnit d =
      ∏ e ∈ d.divisors,
        oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e) := by
  have hinversion :=
    (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq
      (f := normalizedCyclotomicUnit) (g := oneSubPowUnit)).mp
      (fun n hn => normalizedCyclotomicUnit_prod n hn)
  have h := hinversion d hd
  rw [Nat.prod_divisorsAntidiagonal'
    (fun a b => oneSubPowUnit b ^ ArithmeticFunction.moebius a)] at h
  exact h.symm

/-- The same identity in the ambient integral formal-power-series ring. -/
theorem normalizedCyclotomic_series_eq_moebius_product (d : ℕ) (hd : 0 < d) :
    (normalizedCyclotomic d : PowerSeries ℤ) =
      ∏ e ∈ d.divisors,
        (((oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e)) :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  have h := congrArg (fun u : (PowerSeries ℤ)ˣ => (u : PowerSeries ℤ))
    (normalizedCyclotomicUnit_eq_moebius_product d hd)
  simpa using h

/-- The exceptional sign of the first cyclotomic polynomial has no effect
on coefficients in degree at least two. The index-zero case also causes no
issue here, although the Möbius product itself is only used at positive d. -/
theorem normalizedCyclotomic_coeff_eq (d n : ℕ) (hn : 2 ≤ n) :
    (normalizedCyclotomic d).coeff n =
      (Polynomial.cyclotomic d ℤ).coeff n := by
  by_cases hd : d = 1
  · subst d
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    simp [normalizedCyclotomic, Polynomial.cyclotomic_one,
      Polynomial.coeff_one, Polynomial.coeff_X, hn0, hn1,
      Ne.symm hn0, Ne.symm hn1]
  · simp only [normalizedCyclotomic, if_neg hd]

/-- Degree-at-least-two coefficient interface for the unit representation. -/
theorem normalizedCyclotomicUnit_coeff_eq (d n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n (normalizedCyclotomicUnit d : PowerSeries ℤ) =
      (Polynomial.cyclotomic d ℤ).coeff n := by
  simpa using normalizedCyclotomic_coeff_eq d n hn

end A086811Review

end

/- BEGIN exact component WeightedNormalization.lean -/

/-!
# Exact rational normalization and the odd-weight slice

These lemmas implement the denominator-clearing and parity-reduction steps in
the A086811 formula. The coefficient function is arbitrary and integer-valued;
connecting it with the rational cyclotomic coefficients is a separate obligation.

Status at authoring: not yet run through Lean.
-/

open scoped BigOperators

namespace OMA.Research.A086811

/-- The rational shape of the exact target, with an integer coefficient function. -/
def weightedAverage (M : ℕ) (c : ℕ → ℤ) : ℚ :=
  (M : ℚ) * ∑ d ∈ M.divisors, (c d : ℚ) / (2 * (d : ℚ))

/-- Twice the average is represented by this integer weighted numerator. -/
def weightedNumerator (M : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * c d

/-- Exact normalization, including the empty divisor sum at `M = 0`.
No truncating rational-to-integer conversion is used. -/
theorem two_mul_weightedAverage (M : ℕ) (c : ℕ → ℤ) :
    2 * weightedAverage M c = (weightedNumerator M c : ℚ) := by
  unfold weightedAverage weightedNumerator
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
  have hM : M ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : d ≠ 0 := by
    intro hz
    have hM0 : M = 0 := by simpa [hz] using hdvd
    exact hM hM0
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hquot : ((M / d : ℕ) : ℚ) * (d : ℚ) = (M : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd)
  rw [← hquot]
  field_simp [hdQ] <;> ring

theorem twice_weightedAverage_is_int (M : ℕ) (c : ℕ → ℤ) :
    ∃ z : ℤ, 2 * weightedAverage M c = (z : ℚ) := by
  exact ⟨weightedNumerator M c, two_mul_weightedAverage M c⟩

theorem weightedAverage_is_int_of_even_numerator (M : ℕ) (c : ℕ → ℤ)
    (h : (2 : ℤ) ∣ weightedNumerator M c) :
    ∃ z : ℤ, weightedAverage M c = (z : ℚ) := by
  exact exists_int_of_two_mul_eq_even (two_mul_weightedAverage M c) h

/-- On a set of indices with odd integer weights, replacing each weight by one
preserves the parity of the sum. The oddness hypothesis is written as `2 | w-1`. -/
theorem two_dvd_weighted_sum_of_odd_weights {α : Type*}
    (s : Finset α) (w c : α → ℤ)
    (hodd : ∀ a ∈ s, (2 : ℤ) ∣ w a - 1)
    (hc : (2 : ℤ) ∣ ∑ a ∈ s, c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a := by
  have hdiff : (2 : ℤ) ∣ ∑ a ∈ s, (w a - 1) * c a := by
    apply two_dvd_finset_sum
    intro a ha
    obtain ⟨k, hk⟩ := hodd a ha
    refine ⟨k * c a, ?_⟩
    rw [hk]
    ring
  have hsum : (∑ a ∈ s, w a * c a) =
      (∑ a ∈ s, (w a - 1) * c a) + ∑ a ∈ s, c a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hsum]
  exact dvd_add hdiff hc

/-- Reduces the full weighted sum to the unweighted odd-weight slice. -/
theorem two_dvd_weighted_sum_of_odd_slice {α : Type*} [DecidableEq α]
    (s evenPart oddPart : Finset α) (w c : α → ℤ)
    (hcover : s = evenPart ∪ oddPart) (hdisjoint : Disjoint evenPart oddPart)
    (heven : ∀ a ∈ evenPart, (2 : ℤ) ∣ w a)
    (hodd : ∀ a ∈ oddPart, (2 : ℤ) ∣ w a - 1)
    (hc : (2 : ℤ) ∣ ∑ a ∈ oddPart, c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a := by
  have hleft : (2 : ℤ) ∣ ∑ a ∈ evenPart, w a * c a := by
    apply two_dvd_finset_sum
    intro a ha
    obtain ⟨k, hk⟩ := heven a ha
    refine ⟨k * c a, ?_⟩
    rw [hk]
    ring
  rw [hcover, Finset.sum_union hdisjoint]
  exact dvd_add hleft (two_dvd_weighted_sum_of_odd_weights oddPart w c hodd hc)

end OMA.Research.A086811

/- BEGIN exact component RationalCoefficientCast.lean -/
/-!
# Generic rational cyclotomic integrality

The numerator parity theorem is combined with the exact, unchanged w07
normalization. This module makes only the coefficient base change and the
generic integration steps; it does not reimplement denominator clearing.
-/

open scoped BigOperators

namespace OMA.Research.A086811.RationalIntegrality

/-- Rational cyclotomic coefficients are the casts of integer coefficients.
The final definitional step closes the ring-hom application explicitly. -/
theorem cyclotomic_coeff_rat_eq_int_cast (d n : ℕ) :
    (Polynomial.cyclotomic d ℚ).coeff n =
      (((Polynomial.cyclotomic d ℤ).coeff n : ℤ) : ℚ) := by
  rw [← Polynomial.map_cyclotomic_int d ℚ, Polynomial.coeff_map] <;> rfl

/-- The rational cyclotomic average has exactly the integer-coefficient
shape handled by the existing normalization theorem. -/
theorem cyclotomic_average_eq_weightedAverage (M n q : ℕ) :
    (M : ℚ) * ∑ d ∈ M.divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) =
      _root_.OMA.Research.A086811.weightedAverage M
        (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
          (Polynomial.cyclotomic (d * q) ℤ).coeff n) := by
  simp only [_root_.OMA.Research.A086811.weightedAverage,
    cyclotomic_coeff_rat_eq_int_cast, Int.cast_add]

end OMA.Research.A086811.RationalIntegrality

/- BEGIN exact component PowerSeriesFiniteCoefficients.lean -/

/-!
Coefficient transport from a finite family of integral formal power series
to finite polynomials, and exact coefficients of one bounded monomial factor.
Project: tharunekam/open-math-agents. Native verification is pending.
-/

open scoped BigOperators

namespace A086811Review

/-- Agreement through a fixed degree is preserved by a finite product, even
when one side is represented by power series and the other by polynomials. -/
theorem powerSeries_product_coefficients_eq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (n : ℕ) (f : ι → PowerSeries ℤ) (g : ι → Polynomial ℤ)
    (hfactor : ∀ i ∈ s, ∀ k ≤ n, PowerSeries.coeff k (f i) = (g i).coeff k) :
    ∀ k ≤ n, PowerSeries.coeff k (∏ i ∈ s, f i) = (∏ i ∈ s, g i).coeff k := by
  classical
  revert hfactor
  induction s using Finset.induction_on with
  | empty =>
      intro hfactor k hk
      simp [Polynomial.coeff_one, PowerSeries.coeff_one]
  | @insert i s hi ih =>
      intro hfactor k hk
      simp only [Finset.prod_insert hi, PowerSeries.coeff_mul, Polynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro ab hab
      have hab' : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hs : ∀ j ∈ s, ∀ t ≤ n,
          PowerSeries.coeff t (f j) = (g j).coeff t := by
        intro j hj t ht
        exact hfactor j (Finset.mem_insert_of_mem hj) t ht
      rw [hfactor i (Finset.mem_insert_self i s) ab.1 (by omega),
        ih hs ab.2 (by omega)]

/-- Positive part size makes each degree correspond to at most one bounded
multiplicity. The bound k <= n guarantees that its multiplicity is included. -/
theorem finite_monomial_factor_coeff (e n k : ℕ) (c : ℕ → ℤ)
    (he : 0 < e) (hk : k ≤ n) :
    (∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ)) (c j)).coeff k =
      if e ∣ k then c (k / e) else 0 := by
  classical
  change (Polynomial.lcoeff ℤ k)
      (∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ)) (c j)) = _
  rw [map_sum]
  change (∑ j : Fin (n + 1),
    (Polynomial.monomial (e * (j : ℕ)) (c j)).coeff k) = _
  simp only [Polynomial.coeff_monomial]
  by_cases hdiv : e ∣ k
  · rw [if_pos hdiv]
    have hbound : k / e < n + 1 := by
      have hle : k / e ≤ k := Nat.div_le_self k e
      omega
    let j0 : Fin (n + 1) := ⟨k / e, hbound⟩
    have hej : e * (j0 : ℕ) = k := Nat.mul_div_cancel' hdiv
    rw [Finset.sum_eq_single j0]
    · simpa [hej, j0]
    · intro j hj hjne
      have hne : e * (j : ℕ) ≠ k := by
        intro h
        have hv : (j : ℕ) = (j0 : ℕ) :=
          Nat.eq_of_mul_eq_mul_left he (h.trans hej.symm)
        exact hjne (Fin.ext hv)
      exact if_neg hne
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j0))
  · rw [if_neg hdiv]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : e * (j : ℕ) ≠ k := by
      intro h
      exact hdiv ⟨(j : ℕ), h.symm⟩
    exact if_neg hne

end A086811Review

/- BEGIN exact component GeometricInverseTail.lean -/
/-!
Low coefficients of the inverse of an integral power-series unit with value
`1 - X^e`. Append after `import Mathlib` in the next, separately reviewed batch.
Project: tharunekam/open-math-agents only.
This is an authored candidate, not an independent review or a kernel result.
-/

open scoped BigOperators

namespace A086811Review

/-- Through degree `n`, the inverse of a unit with value `1 - X^e`, for
positive `e`, agrees with the finite geometric polynomial of `n+1` terms. -/
theorem coeff_unit_inverse_eq_finite_geometric
    (U : (PowerSeries ℤ)ˣ) (e n k : ℕ)
    (he : 0 < e)
    (hu : (U : PowerSeries ℤ) = 1 - PowerSeries.X ^ e)
    (hk : k ≤ n) :
    PowerSeries.coeff k ((U⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (∑ j : Fin (n + 1),
        Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k := by
  classical
  let A : PowerSeries ℤ := (U⁻¹ : (PowerSeries ℤ)ˣ)
  let S : PowerSeries ℤ :=
    ∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ e) ^ j
  have hUA : (U : PowerSeries ℤ) * A = 1 := U.val_inv
  have hgeom :
      (1 - PowerSeries.X ^ e) * S =
        1 - PowerSeries.X ^ (e * (n + 1)) := by
    simpa only [S, pow_mul] using
      (mul_neg_geom_sum (PowerSeries.X ^ e : PowerSeries ℤ) (n + 1))
  have hS : S = A - PowerSeries.X ^ (e * (n + 1)) * A := by
    calc
      S = S * ((U : PowerSeries ℤ) * A) := by rw [hUA, mul_one]
      _ = ((U : PowerSeries ℤ) * S) * A := by ac_rfl
      _ = ((1 - PowerSeries.X ^ e) * S) * A := by rw [hu]
      _ = (1 - PowerSeries.X ^ (e * (n + 1))) * A :=
        congrArg (fun f : PowerSeries ℤ => f * A) hgeom
      _ = A - PowerSeries.X ^ (e * (n + 1)) * A := by
        rw [sub_mul, one_mul]
  have he1 : 1 ≤ e := by omega
  have hlarge : n + 1 ≤ e * (n + 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (n + 1) he1
  have hshift : ¬ e * (n + 1) ≤ k := by omega
  have hvanish :
      PowerSeries.coeff k (PowerSeries.X ^ (e * (n + 1)) * A) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul', if_neg hshift]
  have hcoeff : PowerSeries.coeff k S = PowerSeries.coeff k A := by
    rw [hS, map_sub, hvanish, sub_zero]
  have hpoly : PowerSeries.coeff k S =
      (∑ j : Fin (n + 1),
        Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k := by
    dsimp only [S]
    rw [← Fin.sum_univ_eq_sum_range
      (fun j : ℕ => (PowerSeries.X ^ e : PowerSeries ℤ) ^ j) (n + 1)]
    change (PowerSeries.coeff k)
        (∑ j : Fin (n + 1), (PowerSeries.X ^ e) ^ (j : ℕ)) =
      (Polynomial.lcoeff ℤ k)
        (∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ)) (1 : ℤ))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change PowerSeries.coeff k ((PowerSeries.X ^ e) ^ (j : ℕ)) =
      (Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k
    rw [← pow_mul, PowerSeries.coeff_X_pow, Polynomial.coeff_monomial]
    simp only [eq_comm]
  change PowerSeries.coeff k A = _
  exact hcoeff.symm.trans hpoly

end A086811Review

/- BEGIN exact component UnitFactorCoefficientsTail.lean -/
/-!
The three possible integral Möbius exponents have the finite coefficient
table used by the partition parity proof. Append after the reviewed unit,
geometric-inverse, and finite-coefficient sources. Native check is pending.
Project: tharunekam/open-math-agents only.
-/

open scoped BigOperators

namespace A086811Review

/-- Each exponent in {-1,0,1} gives precisely the bounded monomial factor
through degree n. The inverse case uses an actual power-series unit. -/
theorem oneSubPowUnit_zpow_coeff_eq_finite_factor
    (e n k : ℕ) (z : ℤ) (he : 0 < e) (hk : k ≤ n)
    (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    PowerSeries.coeff k
        ((oneSubPowUnit e ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ))
        (_root_.OMA.Research.A086811.factorCoeff z (j : ℕ))).coeff k := by
  classical
  rcases hz with rfl | rfl | rfl
  · simpa only [zpow_neg_one,
      _root_.OMA.Research.A086811.factorCoeff_neg_one] using
      coeff_unit_inverse_eq_finite_geometric (oneSubPowUnit e) e n k he
        (oneSubPowUnit_coe_of_pos he) hk
  · rw [zpow_zero, Units.val_one,
      finite_monomial_factor_coeff e n k
        (_root_.OMA.Research.A086811.factorCoeff 0) he hk]
    by_cases hk0 : k = 0
    · subst k
      simp [_root_.OMA.Research.A086811.factorCoeff]
    · by_cases hdiv : e ∣ k
      · have hquot : 0 < k / e :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdiv) he
        simp [PowerSeries.coeff_one, hk0, hdiv,
          _root_.OMA.Research.A086811.factorCoeff, Nat.ne_of_gt hquot]
      · simp [PowerSeries.coeff_one, hk0, hdiv]
  · rw [zpow_one, oneSubPowUnit_coe_of_pos he,
      finite_monomial_factor_coeff e n k
        (_root_.OMA.Research.A086811.factorCoeff 1) he hk]
    by_cases hk0 : k = 0
    · subst k
      simp [map_sub, PowerSeries.coeff_X_pow, Nat.ne_of_gt he,
        Ne.symm (Nat.ne_of_gt he), _root_.OMA.Research.A086811.factorCoeff]
    · by_cases hke : k = e
      · subst k
        simp [map_sub, PowerSeries.coeff_X_pow, Nat.ne_of_gt he,
          Nat.div_self he, _root_.OMA.Research.A086811.factorCoeff]
      · by_cases hdiv : e ∣ k
        · have hquot : 0 < k / e :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdiv) he
          have hquot1 : k / e ≠ 1 := by
            intro h
            have hmul : e * (k / e) = k := Nat.mul_div_cancel' hdiv
            rw [h, mul_one] at hmul
            exact hke hmul.symm
          simp [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
            hk0, hke, hdiv, _root_.OMA.Research.A086811.factorCoeff,
            Nat.ne_of_gt hquot, hquot1]
        · simp [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
            hk0, hke, hdiv]

end A086811Review

/- BEGIN exact component CyclotomicCoefficientBridgeTail.lean -/
/-!
The exact coefficient bridge from normalized cyclotomic power-series units
to the finite monomial products used by the all-index parity proof.

Append after the normalized-unit, arithmetic, geometric-inverse, finite
coefficient transport, and three-exponent factor sources. This source does
not assume the cyclotomic-to-product identity as a hypothesis. It is a
candidate until the pinned Lean/Mathlib runtime accepts it.

Project: tharunekam/open-math-agents only.
-/

open scoped BigOperators

noncomputable section

namespace A086811Review

/-- One finite Euler factor, including its constant term. -/
def finiteCyclotomicFactor (n e : ℕ) (z : ℤ) : Polynomial ℤ :=
  ∑ j : Fin (n + 1), Polynomial.monomial (e * (j : ℕ))
    (_root_.OMA.Research.A086811.factorCoeff z (j : ℕ))

private theorem finiteCyclotomicFactor_zero (n e : ℕ) :
    finiteCyclotomicFactor n e 0 = 1 := by
  classical
  unfold finiteCyclotomicFactor
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [_root_.OMA.Research.A086811.factorCoeff]
  · intro j hj hjne
    have hj0 : (j : ℕ) ≠ 0 := by
      intro h
      exact hjne (Fin.ext h)
    simp [_root_.OMA.Research.A086811.factorCoeff, hj0]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ (0 : Fin (n + 1))))

/-- A part above the cutoff cannot change a coefficient through the cutoff.
This uses only the constant-one property of the factor coefficient table. -/
private theorem finiteCyclotomicFactor_coeff_of_cutoff
    (n e k : ℕ) (z : ℤ) (hne : n < e) (hk : k ≤ n) :
    (finiteCyclotomicFactor n e z).coeff k = (1 : Polynomial ℤ).coeff k := by
  have he : 0 < e := by omega
  rw [finiteCyclotomicFactor, finite_monomial_factor_coeff e n k
    (_root_.OMA.Research.A086811.factorCoeff z) he hk]
  by_cases hk0 : k = 0
  · subst k
    simp [_root_.OMA.Research.A086811.factorCoeff]
  · have hdiv : ¬ e ∣ k := by
      intro h
      have he_le : e ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h
      omega
    simp [hdiv, Polynomial.coeff_one, hk0, Ne.symm hk0]

/-- Removing high divisor factors and inserting off-divisor unit factors
gives the same finite product. -/
private theorem divisor_cutoff_product_eq_interval
    {R : Type*} [CommMonoid R] (d n : ℕ) (h : ℕ → R)
    (hd : 0 < d)
    (hoff : ∀ e ∈ Finset.Icc 1 n, ¬ e ∣ d → h e = 1) :
    (∏ e ∈ d.divisors, if e ≤ n then h e else 1) =
      ∏ e ∈ Finset.Icc 1 n, h e := by
  classical
  rw [← Finset.prod_filter]
  apply Finset.prod_subset
  · intro e he
    obtain ⟨hed, hen⟩ := Finset.mem_filter.mp he
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hed, hen⟩
  · intro e he henot
    apply hoff e he
    intro hed
    apply henot
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hed, Nat.ne_of_gt hd⟩,
        (Finset.mem_Icc.mp he).2⟩

private theorem product_Icc_one_eq_product_fin
    {R : Type*} [CommMonoid R] (n : ℕ) (h : ℕ → R) :
    (∏ e ∈ Finset.Icc 1 n, h e) = ∏ i : Fin n, h ((i : ℕ) + 1) := by
  classical
  symm
  refine Finset.prod_bij (fun i _ => (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_lt : (i : ℕ) < n := i.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj hij
    apply Fin.ext
    omega
  · intro e he
    obtain ⟨he1, hen⟩ := Finset.mem_Icc.mp he
    refine ⟨⟨e - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    change e - 1 + 1 = e
    omega
  · intro i hi
    rfl

/-- Every coefficient through the cutoff of the constant-one normalization
is given by the finite part/multiplicity grid, including cutoff zero.
Divisor membership is represented exactly by the zero-extended Möbius
exponent. No reciprocal or coefficient identity is an input hypothesis. -/
theorem normalizedCyclotomic_coeff_eq_finite_product
    (d n k : ℕ) (hd : 0 < d) (hk : k ≤ n) :
    (normalizedCyclotomic d).coeff k =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff k := by
  classical
  let f : ℕ → PowerSeries ℤ := fun e =>
    (((oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e)) :
      (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  let g : ℕ → Polynomial ℤ := fun e =>
    if e ≤ n then finiteCyclotomicFactor n e (mobiusQuotient d e) else 1
  have hfactor : ∀ e ∈ d.divisors, ∀ t ≤ n,
      PowerSeries.coeff t (f e) = (g e).coeff t := by
    intro e hed t ht
    have he : 0 < e := Nat.pos_of_mem_divisors hed
    have hedvd : e ∣ d := (Nat.mem_divisors.mp hed).1
    have hmu : mobiusQuotient d e = ArithmeticFunction.moebius (d / e) := by
      simp only [mobiusQuotient, if_pos hedvd]
    have hz : ArithmeticFunction.moebius (d / e) = -1 ∨
        ArithmeticFunction.moebius (d / e) = 0 ∨
        ArithmeticFunction.moebius (d / e) = 1 := by
      rcases ArithmeticFunction.moebius_eq_or (d / e) with h0 | h1 | hneg
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl hneg
    have hsingle := oneSubPowUnit_zpow_coeff_eq_finite_factor
      e n t (ArithmeticFunction.moebius (d / e)) he ht hz
    change PowerSeries.coeff t
        (((oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e)) :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (if e ≤ n then finiteCyclotomicFactor n e (mobiusQuotient d e) else 1).coeff t
    by_cases hen : e ≤ n
    · rw [if_pos hen, hmu]
      exact hsingle
    · rw [if_neg hen]
      exact hsingle.trans (finiteCyclotomicFactor_coeff_of_cutoff n e t
        (ArithmeticFunction.moebius (d / e)) (Nat.lt_of_not_ge hen) ht)
  have htransport := powerSeries_product_coefficients_eq
    d.divisors n f g hfactor k hk
  have hproduct :
      (∏ e ∈ d.divisors, g e) =
        ∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
          (mobiusQuotient d ((i : ℕ) + 1)) := by
    calc
      (∏ e ∈ d.divisors, g e) =
          ∏ e ∈ Finset.Icc 1 n, finiteCyclotomicFactor n e (mobiusQuotient d e) := by
        apply divisor_cutoff_product_eq_interval d n
          (fun e => finiteCyclotomicFactor n e (mobiusQuotient d e)) hd
        intro e he hed
        simp only [mobiusQuotient, if_neg hed, finiteCyclotomicFactor_zero]
      _ = ∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
          (mobiusQuotient d ((i : ℕ) + 1)) :=
        product_Icc_one_eq_product_fin n
          (fun e => finiteCyclotomicFactor n e (mobiusQuotient d e))
  calc
    (normalizedCyclotomic d).coeff k =
        PowerSeries.coeff k (normalizedCyclotomic d : PowerSeries ℤ) := by simp
    _ = PowerSeries.coeff k (∏ e ∈ d.divisors, f e) := by
      rw [normalizedCyclotomic_series_eq_moebius_product d hd]
    _ = (∏ e ∈ d.divisors, g e).coeff k := htransport
    _ = (∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
        (mobiusQuotient d ((i : ℕ) + 1))).coeff k := congrArg
      (fun P : Polynomial ℤ => P.coeff k) hproduct
    _ = _ := rfl

/-- The exact coefficient grid for an ordinary cyclotomic polynomial.
Degree at least two removes the sole sign exception at cyclotomic index one. -/
theorem cyclotomic_coeff_eq_finite_product
    (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    (Polynomial.cyclotomic d ℤ).coeff n =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff n := by
  rw [← normalizedCyclotomic_coeff_eq d n hn]
  exact normalizedCyclotomic_coeff_eq_finite_product d n n hd (le_refl n)

/-- A new prime above the cutoff reverses every bounded exponent. The
result is literally the two finite products used by the weighted parity
endpoint, with the ordinary cyclotomic sign convention on the left. -/
theorem cyclotomic_pair_coeff_eq_finite_products
    (d n q : ℕ) (hd : 0 < d) (hn : 2 ≤ n)
    (hq : q.Prime) (hnq : n < q) (hqd : ¬ q ∣ d) :
    (Polynomial.cyclotomic d ℤ + Polynomial.cyclotomic (d * q) ℤ).coeff n =
      ((∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))) +
       (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (-mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ)))).coeff n := by
  classical
  have hproduct :
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (mobiusQuotient (d * q) ((i : ℕ) + 1)) (j : ℕ))) =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (-mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))) := by
    apply Finset.prod_congr rfl
    intro i hi
    have he : 0 < (i : ℕ) + 1 := by omega
    have heq : (i : ℕ) + 1 < q := by
      have hi_lt : (i : ℕ) < n := i.isLt
      omega
    have hqe : ¬ q ∣ (i : ℕ) + 1 := by
      intro h
      have hle : q ≤ (i : ℕ) + 1 := Nat.le_of_dvd he h
      omega
    have hflip : mobiusQuotient (d * q) ((i : ℕ) + 1) =
        -mobiusQuotient d ((i : ℕ) + 1) := by
      rw [Nat.mul_comm d q]
      exact mobiusQuotient_mul_prime hq he hqe hqd
    simp only [hflip]
  simp only [Polynomial.coeff_add]
  rw [cyclotomic_coeff_eq_finite_product d n hd hn,
    cyclotomic_coeff_eq_finite_product (d * q) n (Nat.mul_pos hd hq.pos) hn,
    hproduct]

end A086811Review

end

/- BEGIN exact component GeneralIntegralityTail.lean -/
/-!
General all-index integrality composition for n>=5. Append after the finite
polynomial parity, cyclotomic coefficient bridge, and the existing checked
weighted-normalization and rational-coefficient interfaces.

This uses the exact rational cyclotomic formula. It assumes positive M,
coverage of all odd primes through n, and exclusion of the new prime q.
Primorial specialization and indices two, three, and four remain separate.
Native verification of this new composition is pending.
Project: tharunekam/open-math-agents only.
-/

open scoped BigOperators

namespace A086811Review

/-- The literal integer cyclotomic numerator has even parity at every
index at least five, whenever M contains every odd prime through that index. -/
theorem cyclotomic_weighted_numerator_even_of_prime_cover
    (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n)) := by
  classical
  let P : ℕ → Polynomial ℤ := fun d =>
    (∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
      (mobiusQuotient d ((i : ℕ) + 1))) +
    (∏ i : Fin n, finiteCyclotomicFactor n ((i : ℕ) + 1)
      (-mobiusQuotient d ((i : ℕ) + 1)))
  have hcoeff : ∀ d ∈ M.divisors,
      (Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n = (P d).coeff n := by
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hqd : ¬ q ∣ d := by
      intro h
      exact hqM (dvd_trans h (Nat.mem_divisors.mp hd).1)
    simpa only [P, finiteCyclotomicFactor, Polynomial.coeff_add] using
      cyclotomic_pair_coeff_eq_finite_products d n q hd0 (by omega) hq hnq hqd
  have hsum :
      (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
        ((Polynomial.cyclotomic d ℤ).coeff n +
          (Polynomial.cyclotomic (d * q) ℤ).coeff n)) =
      ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * (P d).coeff n := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [hcoeff d hd]
  rw [hsum]
  simpa only [P, finiteCyclotomicFactor] using
    finite_product_coefficient_weighted_sum_even M n hM hn hprimes

/-- Exact rational integrality under prime coverage, for every index n>=5.
No cyclotomic expansion, reciprocal identity, or numerator parity premise
is assumed. The denominator-clearing argument is the existing checked one. -/
theorem cyclotomic_average_is_int_of_prime_cover
    (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    ∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
      ((Polynomial.cyclotomic d ℚ).coeff n +
        (Polynomial.cyclotomic (d * q) ℚ).coeff n) /
          (2 * (d : ℚ)) = (z : ℚ) := by
  have hnum : (2 : ℤ) ∣ _root_.OMA.Research.A086811.weightedNumerator M
      (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) := by
    simpa only [_root_.OMA.Research.A086811.weightedNumerator] using
      (even_iff_two_dvd.mp
        (cyclotomic_weighted_numerator_even_of_prime_cover
          M n q hM hn hprimes hq hnq hqM))
  obtain ⟨z, hz⟩ :=
    _root_.OMA.Research.A086811.weightedAverage_is_int_of_even_numerator M
      (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) hnum
  exact ⟨z, (_root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_average_eq_weightedAverage
    M n q).trans hz⟩

end A086811Review

example {ι : Type*} [_root_.DecidableEq ι]
    (s : _root_.Finset ι) (n : ℕ)
    (f : ι → _root_.PowerSeries ℤ) (g : ι → _root_.Polynomial ℤ)
    (hfactor : ∀ i ∈ s, ∀ k ≤ n, _root_.PowerSeries.coeff k (f i) = (g i).coeff k) :
    ∀ k ≤ n, _root_.PowerSeries.coeff k (∏ i ∈ s, f i) = (∏ i ∈ s, g i).coeff k :=
  _root_.A086811Review.powerSeries_product_coefficients_eq s n f g hfactor

example (e n k : ℕ) (c : ℕ → ℤ) (he : 0 < e) (hk : k ≤ n) :
    (∑ j : _root_.Fin (n + 1),
      _root_.Polynomial.monomial (e * (j : ℕ)) (c j)).coeff k =
      if e ∣ k then c (k / e) else 0 :=
  _root_.A086811Review.finite_monomial_factor_coeff e n k c he hk

example (U : (_root_.PowerSeries ℤ)ˣ) (e n k : ℕ)
    (he : 0 < e)
    (hu : (U : _root_.PowerSeries ℤ) = 1 - _root_.PowerSeries.X ^ e)
    (hk : k ≤ n) :
    _root_.PowerSeries.coeff k
        ((U⁻¹ : (_root_.PowerSeries ℤ)ˣ) : _root_.PowerSeries ℤ) =
      (∑ j : _root_.Fin (n + 1),
        _root_.Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k :=
  _root_.A086811Review.coeff_unit_inverse_eq_finite_geometric U e n k he hu hk

example (e n k : ℕ) (z : ℤ) (he : 0 < e) (hk : k ≤ n)
    (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    _root_.PowerSeries.coeff k
        ((_root_.A086811Review.oneSubPowUnit e ^ z :
          (_root_.PowerSeries ℤ)ˣ) : _root_.PowerSeries ℤ) =
      (∑ j : _root_.Fin (n + 1), _root_.Polynomial.monomial (e * (j : ℕ))
        (_root_.OMA.Research.A086811.factorCoeff z (j : ℕ))).coeff k :=
  _root_.A086811Review.oneSubPowUnit_zpow_coeff_eq_finite_factor e n k z he hk hz

example (d n k : ℕ) (hd : 0 < d) (hk : k ≤ n) :
    (_root_.A086811Review.normalizedCyclotomic d).coeff k =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff k := by
  exact _root_.A086811Review.normalizedCyclotomic_coeff_eq_finite_product d n k hd hk

example (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    (Polynomial.cyclotomic d ℤ).coeff n =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff n := by
  exact _root_.A086811Review.cyclotomic_coeff_eq_finite_product d n hd hn

example (d n q : ℕ) (hd : 0 < d) (hn : 2 ≤ n)
    (hq : q.Prime) (hnq : n < q) (hqd : ¬ q ∣ d) :
    (Polynomial.cyclotomic d ℤ + Polynomial.cyclotomic (d * q) ℤ).coeff n =
      ((∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))) +
       (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (-_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ)))).coeff n := by
  exact _root_.A086811Review.cyclotomic_pair_coeff_eq_finite_products d n q hd hn hq hnq hqd

example (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((_root_.Polynomial.cyclotomic d ℤ).coeff n +
        (_root_.Polynomial.cyclotomic (d * q) ℤ).coeff n)) :=
  _root_.A086811Review.cyclotomic_weighted_numerator_even_of_prime_cover
    M n q hM hn hprimes hq hnq hqM

example (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    ∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
      ((_root_.Polynomial.cyclotomic d ℚ).coeff n +
        (_root_.Polynomial.cyclotomic (d * q) ℚ).coeff n) /
          (2 * (d : ℚ)) = (z : ℚ) :=
  _root_.A086811Review.cyclotomic_average_is_int_of_prime_cover
    M n q hM hn hprimes hq hnq hqM

theorem MathFleetW03Guard.powerSeries_product_coefficients_eq {ι : Type*} [_root_.DecidableEq ι]
    (s : _root_.Finset ι) (n : ℕ)
    (f : ι → _root_.PowerSeries ℤ) (g : ι → _root_.Polynomial ℤ)
    (hfactor : ∀ i ∈ s, ∀ k ≤ n, _root_.PowerSeries.coeff k (f i) = (g i).coeff k) :
    ∀ k ≤ n, _root_.PowerSeries.coeff k (∏ i ∈ s, f i) = (∏ i ∈ s, g i).coeff k :=
  _root_.A086811Review.powerSeries_product_coefficients_eq s n f g hfactor

theorem MathFleetW03Guard.finite_monomial_factor_coeff (e n k : ℕ) (c : ℕ → ℤ) (he : 0 < e) (hk : k ≤ n) :
    (∑ j : _root_.Fin (n + 1),
      _root_.Polynomial.monomial (e * (j : ℕ)) (c j)).coeff k =
      if e ∣ k then c (k / e) else 0 :=
  _root_.A086811Review.finite_monomial_factor_coeff e n k c he hk

theorem MathFleetW03Guard.coeff_unit_inverse_eq_finite_geometric (U : (_root_.PowerSeries ℤ)ˣ) (e n k : ℕ)
    (he : 0 < e)
    (hu : (U : _root_.PowerSeries ℤ) = 1 - _root_.PowerSeries.X ^ e)
    (hk : k ≤ n) :
    _root_.PowerSeries.coeff k
        ((U⁻¹ : (_root_.PowerSeries ℤ)ˣ) : _root_.PowerSeries ℤ) =
      (∑ j : _root_.Fin (n + 1),
        _root_.Polynomial.monomial (e * (j : ℕ)) (1 : ℤ)).coeff k :=
  _root_.A086811Review.coeff_unit_inverse_eq_finite_geometric U e n k he hu hk

theorem MathFleetW03Guard.oneSubPowUnit_zpow_coeff_eq_finite_factor (e n k : ℕ) (z : ℤ) (he : 0 < e) (hk : k ≤ n)
    (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    _root_.PowerSeries.coeff k
        ((_root_.A086811Review.oneSubPowUnit e ^ z :
          (_root_.PowerSeries ℤ)ˣ) : _root_.PowerSeries ℤ) =
      (∑ j : _root_.Fin (n + 1), _root_.Polynomial.monomial (e * (j : ℕ))
        (_root_.OMA.Research.A086811.factorCoeff z (j : ℕ))).coeff k :=
  _root_.A086811Review.oneSubPowUnit_zpow_coeff_eq_finite_factor e n k z he hk hz

theorem MathFleetW03Guard.normalizedCyclotomic_coeff_eq_finite_product (d n k : ℕ) (hd : 0 < d) (hk : k ≤ n) :
    (_root_.A086811Review.normalizedCyclotomic d).coeff k =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff k := by
  exact _root_.A086811Review.normalizedCyclotomic_coeff_eq_finite_product d n k hd hk

theorem MathFleetW03Guard.cyclotomic_coeff_eq_finite_product (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    (Polynomial.cyclotomic d ℤ).coeff n =
      (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))).coeff n := by
  exact _root_.A086811Review.cyclotomic_coeff_eq_finite_product d n hd hn

theorem MathFleetW03Guard.cyclotomic_pair_coeff_eq_finite_products (d n q : ℕ) (hd : 0 < d) (hn : 2 ≤ n)
    (hq : q.Prime) (hnq : n < q) (hqd : ¬ q ∣ d) :
    (Polynomial.cyclotomic d ℤ + Polynomial.cyclotomic (d * q) ℤ).coeff n =
      ((∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ))) +
       (∏ i : Fin n, ∑ j : Fin (n + 1),
        Polynomial.monomial (((i : ℕ) + 1) * (j : ℕ))
          (_root_.OMA.Research.A086811.factorCoeff
            (-_root_.A086811Review.mobiusQuotient d ((i : ℕ) + 1)) (j : ℕ)))).coeff n := by
  exact _root_.A086811Review.cyclotomic_pair_coeff_eq_finite_products d n q hd hn hq hnq hqd

theorem MathFleetW03Guard.cyclotomic_weighted_numerator_even_of_prime_cover (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((_root_.Polynomial.cyclotomic d ℤ).coeff n +
        (_root_.Polynomial.cyclotomic (d * q) ℤ).coeff n)) :=
  _root_.A086811Review.cyclotomic_weighted_numerator_even_of_prime_cover
    M n q hM hn hprimes hq hnq hqM

theorem MathFleetW03Guard.cyclotomic_average_is_int_of_prime_cover (M n q : ℕ) (hM : 0 < M) (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M)
    (hq : q.Prime) (hnq : n < q) (hqM : ¬ q ∣ M) :
    ∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
      ((_root_.Polynomial.cyclotomic d ℚ).coeff n +
        (_root_.Polynomial.cyclotomic (d * q) ℚ).coeff n) /
          (2 * (d : ℚ)) = (z : ℚ) :=
  _root_.A086811Review.cyclotomic_average_is_int_of_prime_cover
    M n q hM hn hprimes hq hnq hqM

#print axioms A086811Review.powerSeries_product_coefficients_eq
#print axioms A086811Review.finite_monomial_factor_coeff
#print axioms A086811Review.coeff_unit_inverse_eq_finite_geometric
#print axioms A086811Review.oneSubPowUnit_zpow_coeff_eq_finite_factor
#print axioms A086811Review.normalizedCyclotomic_coeff_eq_finite_product
#print axioms A086811Review.cyclotomic_coeff_eq_finite_product
#print axioms A086811Review.cyclotomic_pair_coeff_eq_finite_products
#print axioms A086811Review.cyclotomic_weighted_numerator_even_of_prime_cover
#print axioms A086811Review.cyclotomic_average_is_int_of_prime_cover
#print axioms MathFleetW03Guard.powerSeries_product_coefficients_eq
#print axioms MathFleetW03Guard.finite_monomial_factor_coeff
#print axioms MathFleetW03Guard.coeff_unit_inverse_eq_finite_geometric
#print axioms MathFleetW03Guard.oneSubPowUnit_zpow_coeff_eq_finite_factor
#print axioms MathFleetW03Guard.normalizedCyclotomic_coeff_eq_finite_product
#print axioms MathFleetW03Guard.cyclotomic_coeff_eq_finite_product
#print axioms MathFleetW03Guard.cyclotomic_pair_coeff_eq_finite_products
#print axioms MathFleetW03Guard.cyclotomic_weighted_numerator_even_of_prime_cover
#print axioms MathFleetW03Guard.cyclotomic_average_is_int_of_prime_cover
