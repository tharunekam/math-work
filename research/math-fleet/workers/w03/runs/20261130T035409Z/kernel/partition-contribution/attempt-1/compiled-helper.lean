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

example {p u e : ℕ} (hp : _root_.Nat.Prime p) (he : 0 < e)
    (hpe : ¬ p ∣ e) (hpu : ¬ p ∣ u) :
    (if e ∣ p * u then _root_.ArithmeticFunction.moebius (p * u / e) else (0 : ℤ)) =
      -(if e ∣ u then _root_.ArithmeticFunction.moebius (u / e) else (0 : ℤ)) :=
  _root_.A086811Review.mobiusQuotient_mul_prime hp he hpe hpu

example {p d e : ℕ} (hp : _root_.Nat.Prime p) (he : 0 < e)
    (hpe : ¬ p ∣ e) (hpd : p ^ 2 ∣ d) :
    (if e ∣ d then _root_.ArithmeticFunction.moebius (d / e) else (0 : ℤ)) = 0 :=
  _root_.A086811Review.mobiusQuotient_eq_zero_of_sq_dvd hp he hpe hpd

example (M n : ℕ) (J : _root_.Finset ℕ) (m : ℕ → ℕ)
    (hM : 0 < M)
    (hparts : ∀ e ∈ J, 0 < e)
    (hmult : ∀ e ∈ J, 0 < m e)
    (hsum : (∑ e ∈ J, e * m e) = n)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, _root_.Nat.Prime p → _root_.Odd p → p ≤ n → p ∣ M) :
    _root_.Even (∑ d ∈ _root_.Nat.divisors M, ((M / d : ℕ) : ℤ) *
      _root_.OMA.Research.A086811.symmetrizedContribution J
        (fun e => if e ∣ d then _root_.ArithmeticFunction.moebius (d / e) else (0 : ℤ)) m) :=
  _root_.A086811Review.partition_contribution_weighted_sum_even
    M n J m hM hparts hmult hsum hn hprimes

theorem MathFleetW03Guard.mobiusQuotient_mul_prime {p u e : ℕ} (hp : _root_.Nat.Prime p) (he : 0 < e)
    (hpe : ¬ p ∣ e) (hpu : ¬ p ∣ u) :
    (if e ∣ p * u then _root_.ArithmeticFunction.moebius (p * u / e) else (0 : ℤ)) =
      -(if e ∣ u then _root_.ArithmeticFunction.moebius (u / e) else (0 : ℤ)) :=
  _root_.A086811Review.mobiusQuotient_mul_prime hp he hpe hpu

theorem MathFleetW03Guard.mobiusQuotient_eq_zero_of_sq_dvd {p d e : ℕ} (hp : _root_.Nat.Prime p) (he : 0 < e)
    (hpe : ¬ p ∣ e) (hpd : p ^ 2 ∣ d) :
    (if e ∣ d then _root_.ArithmeticFunction.moebius (d / e) else (0 : ℤ)) = 0 :=
  _root_.A086811Review.mobiusQuotient_eq_zero_of_sq_dvd hp he hpe hpd

theorem MathFleetW03Guard.partition_contribution_weighted_sum_even (M n : ℕ) (J : _root_.Finset ℕ) (m : ℕ → ℕ)
    (hM : 0 < M)
    (hparts : ∀ e ∈ J, 0 < e)
    (hmult : ∀ e ∈ J, 0 < m e)
    (hsum : (∑ e ∈ J, e * m e) = n)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, _root_.Nat.Prime p → _root_.Odd p → p ≤ n → p ∣ M) :
    _root_.Even (∑ d ∈ _root_.Nat.divisors M, ((M / d : ℕ) : ℤ) *
      _root_.OMA.Research.A086811.symmetrizedContribution J
        (fun e => if e ∣ d then _root_.ArithmeticFunction.moebius (d / e) else (0 : ℤ)) m) :=
  _root_.A086811Review.partition_contribution_weighted_sum_even
    M n J m hM hparts hmult hsum hn hprimes

#print axioms A086811Review.mobiusQuotient_mul_prime
#print axioms A086811Review.mobiusQuotient_eq_zero_of_sq_dvd
#print axioms A086811Review.partition_contribution_weighted_sum_even
#print axioms MathFleetW03Guard.mobiusQuotient_mul_prime
#print axioms MathFleetW03Guard.mobiusQuotient_eq_zero_of_sq_dvd
#print axioms MathFleetW03Guard.partition_contribution_weighted_sum_even
