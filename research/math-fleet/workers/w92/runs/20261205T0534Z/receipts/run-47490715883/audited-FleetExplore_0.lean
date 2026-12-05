import Mathlib
import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2

/-! An exact primality criterion for the even-denominator floor construction.
The qualifying range and both primality directions are specified by the final theorem.
The canonical R2.H1 proof is by @ivillar and the R2 reduction by @OrangeHeadz. -/


-- Step Erdos470.erdos_470.parts.ii.R2.H1: hypothesis H1 of reduction Erdos470.erdos_470.parts.ii.R2
-- Credit: @ivillar
-- Proof outline: sigma(n) = A > B = 2n gives abundance. If a set s of proper divisors summed to n,
-- its complement T would sum to A - B < q, so T avoids multiples of q and lies in the divisors of
-- 2^k p; its elements prime to p are divisors of 2^k (sum < 2^(k+1) < p), the rest are multiples
-- of p, so (A - B) % p < 2^(k+1), a contradiction. Every proper divisor 2^i p^a q^b is not abundant
-- by a direct bound on its divisor sum.

open Finset

namespace OMA.W3Erdos470R2H1

theorem sig_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ i ∈ (m * n).divisors, i) = (∑ i ∈ m.divisors, i) * ∑ i ∈ n.divisors, i := by
  simp only [← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem sig_prime {p : ℕ} (hp : p.Prime) : (∑ i ∈ p.divisors, i) = p + 1 := by
  rw [hp.sum_divisors]

theorem sig_two_pow (i : ℕ) : (∑ x ∈ (2 ^ i).divisors, x) + 1 = 2 ^ (i + 1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction i with
  | zero => simp
  | succ j ih => rw [sum_range_succ, pow_succ 2 (j + 1)]; omega

theorem cop_two_pow {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (i : ℕ) : (2 ^ i).Coprime p :=
  Nat.Coprime.pow_left i ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))

theorem aux (s M K p q : ℕ) (hs : s + 1 = M) (hM : M ≤ K) (hp : 2 * K < p) (hq : 2 * K < q) :
    s * (p + 1) * (q + 1) ≤ M * p * q := by
  subst hs
  have h1 : 2 * K + 1 ≤ p := hp
  have h2 : 2 * K + 1 ≤ q := hq
  zify at *
  have e1 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have e2 := mul_le_mul_of_nonneg_right hM (show (0 : ℤ) ≤ p + q + 1 by positivity)
  nlinarith

theorem not_weird_of {d : ℕ} (h : 2 * d ≥ ∑ x ∈ d.divisors, x) : ¬ d.Weird := by
  rintro ⟨ha, -⟩
  rw [Nat.abundant_iff_sum_divisors] at ha
  omega

theorem key : ∀ k p q : ℕ, p.Prime → q.Prime → 2 ^ (k + 1) < p → 2 ^ (k + 1) < q → p ≠ q →
    2 ^ (k + 1) * p * q < (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) →
    (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) < 2 ^ (k + 1) * p * q + q →
    2 ^ (k + 1) ≤ ((2 ^ (k + 1) - 1) * (p + 1) * (q + 1) - 2 ^ (k + 1) * p * q) % p →
    Erdos470.PrimitiveWeird (2 ^ k * p * q) := by
  intro k p q hp hq hNp hNq hpq hAB hAq hmod
  set N := 2 ^ (k + 1) with hN
  have hK : N = 2 * 2 ^ k := by rw [hN, pow_succ]; ring
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2p : 2 < p := by omega
  have h2q : 2 < q := by omega
  have cp : (2 ^ k).Coprime p := cop_two_pow hp h2p k
  have cq : (2 ^ k * p).Coprime q :=
    Nat.Coprime.mul_left (cop_two_pow hq h2q k) ((Nat.coprime_primes hp hq).2 hpq)
  have s2k := sig_two_pow k
  -- sigma of n
  have hsig : (∑ i ∈ (2 ^ k * p * q).divisors, i) = (N - 1) * (p + 1) * (q + 1) := by
    rw [sig_mul cq, sig_mul cp, sig_prime hp, sig_prime hq]
    have : (∑ x ∈ (2 ^ k).divisors, x) = N - 1 := by omega
    rw [this]
  have hn0 : 2 ^ k * p * q ≠ 0 := by positivity
  have hB : N * p * q = 2 * (2 ^ k * p * q) := by rw [hK]; ring
  set A := (N - 1) * (p + 1) * (q + 1) with hA
  set n := 2 ^ k * p * q with hn
  have hpd : (∑ i ∈ n.properDivisors, i) + n = A := by
    rw [← hsig, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- abundant
    rw [Nat.abundant_iff_sum_divisors, hsig]
    omega
  · -- not pseudoperfect
    rintro ⟨-, s, hs, hsum⟩
    set T := n.properDivisors \ s with hT
    have hTs : (∑ i ∈ T, i) + n + n = A := by
      rw [← hpd, ← Finset.sum_sdiff hs, hsum]
    have hTq : ∀ d ∈ T, ¬ q ∣ d := by
      intro d hd hqd
      have hdn : d ∣ n := (Nat.mem_properDivisors.1 (Finset.sdiff_subset hd)).1
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
      have h1 : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hd
      have h2 : q ≤ d := Nat.le_of_dvd hd0 hqd
      omega
    have hsplit := Finset.sum_filter_add_sum_filter_not T (fun d => p ∣ d) (fun i => i)
    have hdvd : p ∣ ∑ i ∈ T.filter (fun d => p ∣ d), i := Finset.dvd_sum (fun i hi => (Finset.mem_filter.1 hi).2)
    obtain ⟨y, hy⟩ := hdvd
    have hsub : T.filter (fun d => ¬ p ∣ d) ⊆ (2 ^ k).divisors := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hdn : d ∣ n := (Nat.mem_properDivisors.1 (Finset.sdiff_subset hd.1)).1
      have c1 : d.Coprime q := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2 (hTq d hd.1)))
      have c2 : d.Coprime p := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd.2))
      have h3 : d ∣ 2 ^ k * p := c1.dvd_of_dvd_mul_right hdn
      have h4 : d ∣ 2 ^ k := c2.dvd_of_dvd_mul_right h3
      exact Nat.mem_divisors.2 ⟨h4, by positivity⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
    set x := ∑ i ∈ T.filter (fun d => ¬ p ∣ d), i with hx
    have hxN : x < N := by omega
    have hAB' : A - N * p * q = x + p * y := by omega
    rw [hAB', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · -- proper divisors are not weird
    intro d hd
    rw [Nat.mem_properDivisors] at hd
    obtain ⟨hdn, hdlt⟩ := hd
    obtain ⟨y, z, hy, hz, rfl⟩ := dvd_mul.1 hdn
    obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.1 hy
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hu
    have si := sig_two_pow i
    have hMi : 2 ^ (i + 1) ≤ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hM2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    rcases (Nat.dvd_prime hp).1 hv with h1 | h1 <;> rcases (Nat.dvd_prime hq).1 hz with h2 | h2 <;>
      rw [h1, h2] at hdlt ⊢
    · apply not_weird_of
      simp only [mul_one]
      omega
    · apply not_weird_of
      rw [mul_one, sig_mul (cop_two_pow hq h2q i), sig_prime hq]
      set s := ∑ x ∈ (2 ^ i).divisors, x
      nlinarith
    · apply not_weird_of
      rw [mul_one, sig_mul (cop_two_pow hp h2p i), sig_prime hp]
      set s := ∑ x ∈ (2 ^ i).divisors, x
      nlinarith
    · apply not_weird_of
      have cpi : (2 ^ i * p).Coprime q :=
        Nat.Coprime.mul_left (cop_two_pow hq h2q i) ((Nat.coprime_primes hp hq).2 hpq)
      rw [sig_mul cpi, sig_mul (cop_two_pow hp h2p i), sig_prime hp, sig_prime hq]
      have hik : i < k := by
        rcases Nat.lt_or_ge i k with h | h
        · exact h
        · exfalso; have : i = k := by omega
          subst this; omega
      have hMk : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := aux (∑ x ∈ (2 ^ i).divisors, x) (2 ^ (i + 1)) (2 ^ k) p q si hMk (by omega) (by omega)
      rw [hM2] at this
      linarith

end OMA.W3Erdos470R2H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos470_erdos_470_parts_ii_R2.H1
  exact OMA.W3Erdos470R2H1.key

-- Exact R2.H1 proof above: @ivillar, upstream ab2cc0806bb982e6b8a0704a38fea3a2556dd2dc.
-- The following arithmetic is the W92 source verified by run 47487592101.

/-! Exact floor partners for the second primitive-weird-number criterion. -/

namespace W92.R2Arithmetic

private theorem openCell (p u x : ℕ) (hu : u ≤ p) :
    (∃ j : ℕ, j * p < x ∧ x < j * p + u) ↔ 0 < x % p ∧ x % p < u := by
  constructor
  · rintro ⟨j, hlo, hhi⟩
    let d := x - j * p
    have hd : x = j * p + d := by dsimp [d]; omega
    have hdu : d < u := by omega
    have hdp : d < p := by omega
    have hr : x % p = d := by
      rw [hd, Nat.add_mod]
      simp [Nat.mod_eq_of_lt hdp]
    omega
  · rintro ⟨hlo, hhi⟩
    have hd := Nat.mod_add_div x p
    rw [Nat.mul_comm p (x / p)] at hd
    exact ⟨x / p, by omega, by omega⟩

private theorem complementaryResidues (p t u a b : ℕ)
    (hp : 0 < p) (ht : 0 < t)
    (hwidth : t + u = p + 1) (hab : a + b = t * p) :
    t ≤ a % p ↔ 0 < b % p ∧ b % p < u := by
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  let z := a % p + b % p
  have hz : z % p = 0 := by
    dsimp [z]
    rw [← Nat.add_mod, hab]
    simp
  have hsum : z = 0 ∨ z = p := by
    by_cases h : z < p
    · exact Or.inl (by rwa [Nat.mod_eq_of_lt h] at hz)
    · have hsmall : z - p < p := by dsimp [z] at *; omega
      have he : z = (z - p) + p := by omega
      have hmod : z % p = (z - p) % p := by
        calc
          z % p = ((z - p) + p) % p := congrArg (fun n : ℕ => n % p) he
          _ = (z - p) % p := by simp
      rw [hmod, Nat.mod_eq_of_lt hsmall] at hz
      exact Or.inr (by omega)
  dsimp [z] at hsum
  omega

/-- With s=t-1 and u=p-s, the raw divisor-sum excess plus u(q+1) is t*p. -/
theorem excessComplement {s u p q : ℕ} (hs : s + u = p)
    (hab : (s + 1) * p * q ≤ s * (p + 1) * (q + 1)) :
    (s * (p + 1) * (q + 1) - (s + 1) * p * q) + u * (q + 1) = (s + 1) * p := by
  have h : s * (p + 1) * (q + 1) + u * (q + 1) =
      (s + 1) * p * q + (s + 1) * p := by
    rw [← hs]
    ring
  omega

/-- Exact residue test in the upstream R2 criterion as a strict interval for a multiple of p. -/
theorem residueIffOpenMultiple {s u p q : ℕ} (hs : s + u = p) (hp : 0 < p)
    (hab : (s + 1) * p * q ≤ s * (p + 1) * (q + 1)) :
    s + 1 ≤ (s * (p + 1) * (q + 1) - (s + 1) * p * q) % p ↔
      ∃ j : ℕ, u * q < j * p ∧ j * p < u * (q + 1) := by
  have hu : u ≤ p := by omega
  rw [complementaryResidues p (s + 1) u _ (u * (q + 1)) hp (by omega)
        (by omega) (excessComplement hs hab), ← openCell p u _ hu]
  simp only [Nat.mul_add, Nat.mul_one]
  constructor
  · rintro ⟨j, h₁, h₂⟩
    exact ⟨j, by omega, h₁⟩
  · rintro ⟨j, h₁, h₂⟩
    exact ⟨j, h₂, by omega⟩

/-- The remainder from the floor construction determines the *exact* abundance. -/
theorem floorFamilyExcess {s u p q b r : ℕ} (hs : s + u = p)
    (hline : u * q + (b * p + r) = s * p) :
    s * (p + 1) * (q + 1) = (s + 1) * p * q + (s + (b * p + r)) := by
  have h : s * (p + 1) * (q + 1) + u * q = (s + 1) * p * q + s * p + s := by
    rw [← hs]
    ring
  omega

/-- This single inequality tests whether a floor candidate has abundance strictly below q. -/
theorem floorFamilyCutoff {s u p q b r : ℕ} (hs : s + u = p) (hu : 0 < u)
    (hline : u * q + (b * p + r) = s * p) :
    s + (b * p + r) < q ↔ (u + 1) * (b * p + r) < s ^ 2 := by
  have hsquare : s * p = s ^ 2 + u * s := by rw [← hs]; ring
  let y := b * p + r
  have hy : u * q + y = s ^ 2 + u * s := hline.trans hsquare
  change s + y < q ↔ (u + 1) * y < s ^ 2
  constructor
  · intro h
    have hmul := Nat.mul_lt_mul_of_pos_left h hu
    nlinarith only [hmul, hy]
  · intro h
    by_contra! hle
    have hmul := Nat.mul_le_mul_left u hle
    nlinarith only [hmul, hy, h]

/-- An odd numerator j and even denominator u give an explicit R2 partner.
Only primality of both entries must be checked separately. -/
theorem evenFloorPartner {s p u j b : ℕ} (hu : 0 < u) (hs : s + u = p)
    (hj : j + b = s) (hb : 2 ≤ b) (hwide : (b + 1) * u ≤ j)
    (heu : u % 2 = 0) (hoj : j % 2 = 1) (hop : p % 2 = 1) :
    let q := j * p / u
    let e := s * (p + 1) * (q + 1) - (s + 1) * p * q
    s + 1 < p ∧ s + 1 < q ∧ p ≠ q ∧ 0 < e ∧ e < q ∧ s + 1 ≤ e % p := by
  let q := j * p / u
  let r := j * p % u
  let e := s * (p + 1) * (q + 1) - (s + 1) * p * q
  change s + 1 < p ∧ s + 1 < q ∧ p ≠ q ∧ 0 < e ∧ e < q ∧ s + 1 ≤ e % p
  have hr : r < u := Nat.mod_lt _ hu
  have hd : u * q + r = j * p := (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  have hodd : (j * p) % 2 = 1 := by rw [Nat.mul_mod, hoj, hop]
  have hrpos : 0 < r := by
    by_contra! hrzero
    have heq : j * p = u * q := by omega
    rw [heq, Nat.mul_mod, heu] at hodd
    simp at hodd
  have hsplit : j * p + b * p = s * p := by rw [← hj]; ring
  have hline : u * q + (b * p + r) = s * p := by omega
  have hab := floorFamilyExcess hs hline
  have he : e = b * p + (s + r) := by dsimp [e]; omega
  have hsr : s + r < p := by omega
  have hrem : e % p = s + r := by
    rw [he, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hsr]
  have hq : (b + 1) * p ≤ q := by
    apply (Nat.le_div_iff_mul_le hu).2
    calc
      (b + 1) * p * u = ((b + 1) * u) * p := by ring
      _ ≤ j * p := Nat.mul_le_mul_right p hwide
  have htwo : 2 * p ≤ (b + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hnext : (b + 1) * p = b * p + p := by ring
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end W92.R2Arithmetic

namespace W92.FloorPrime

/-- A positive even denominator and the floor of an odd multiple of the first prime. -/
def PrimePair (k p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ ∃ s u j b : ℕ,
    s + 1 = 2 ^ (k + 1) ∧ 0 < u ∧ s + u = p ∧ j + b = s ∧
    2 ≤ b ∧ (b + 1) * u ≤ j ∧ u % 2 = 0 ∧ j % 2 = 1 ∧ p % 2 = 1 ∧
    q = j * p / u

/-- Each prime pair gives a primitive weird number, using @ivillar's checked R2.H1. -/
theorem primitiveWeird_of_primePair {k p q : ℕ} (h : PrimePair k p q) :
    Erdos470.PrimitiveWeird (2 ^ k * p * q) := by
  obtain ⟨hp, hq, s, u, j, b, hs, hu, hsp, hj, hb, hwide, heu, hoj, hop, rfl⟩ := h
  obtain ⟨hltp, hltq, hne, hepos, hecut, heres⟩ :=
    W92.R2Arithmetic.evenFloorPartner hu hsp hj hb hwide heu hoj hop
  apply OMA.W3Erdos470R2H1.key k p (j * p / u) hp hq
  · simpa only [← hs] using hltp
  · simpa only [← hs] using hltq
  · exact hne
  · rw [← hs, Nat.add_sub_cancel]
    omega
  · rw [← hs, Nat.add_sub_cancel]
    omega
  · simpa only [← hs, Nat.add_sub_cancel] using heres

/-- Arbitrarily large exponents meeting this explicit two-prime test settle the exact original target. -/
theorem infinitude_of_unbounded_primePairs
    (h : ∀ K : ℕ, ∃ k p q : ℕ, K ≤ k ∧ PrimePair k p q) :
    type_of% @Erdos470.erdos_470.parts.ii := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨k, p, q, hk, hpair⟩ := h B
  have hbounded : 2 ^ k * p * q ≤ B := hB (primitiveWeird_of_primePair hpair)
  have hp : 0 < p := hpair.1.pos
  have hq : 0 < q := hpair.2.1.pos
  have hklt : k < 2 ^ k := Nat.lt_two_pow_self
  have hle₁ : 2 ^ k ≤ 2 ^ k * p := Nat.le_mul_of_pos_right _ hp
  have hle₂ : 2 ^ k * p ≤ 2 ^ k * p * q := Nat.le_mul_of_pos_right _ hq
  omega

end W92.FloorPrime



/-!
A dyadic prime divisor gives a constructive witness of pseudoperfection.
The number-theoretic fact is classical (Guy, Unsolved Problems in Number Theory,
1994, p. 47). The multiple-closure argument also appears in the Lean source
Erdos/P470.lean, Erdos470.pseudoperfect_of_dvd, by HowieHwong.
-/

open Finset

namespace W92.Pseudoperfect

private theorem binarySubset (k x : ℕ) (hx : x < 2 ^ (k + 1)) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2 ^ k) ∧ s.sum id = x := by
  induction k generalizing x with
  | zero =>
    have h : x < 2 := by simpa using hx
    interval_cases x
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    have hd : 2 ^ k ∣ (2 : ℕ) ^ (k + 1) := pow_dvd_pow 2 (by omega)
    by_cases h : x < 2 ^ (k + 1)
    · obtain ⟨s, hs, he⟩ := ih x h
      exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩
    · have hx' : x < 2 ^ (k + 1) * 2 := by simpa only [pow_succ 2 (k + 1)] using hx
      have ht : x - 2 ^ (k + 1) < 2 ^ (k + 1) := by omega
      obtain ⟨s, hs, he⟩ := ih _ ht
      have hn : 2 ^ (k + 1) ∉ s := by
        intro hm
        have hl : id (2 ^ (k + 1)) ≤ s.sum id :=
          single_le_sum (f := id) (fun d _ => Nat.zero_le (id d)) hm
        change 2 ^ (k + 1) ≤ s.sum id at hl
        omega
      refine ⟨insert (2 ^ (k + 1)) s, ?_, ?_⟩
      · intro d hds
        rcases mem_insert.mp hds with rfl | hds
        · exact dvd_rfl
        · exact (hs d hds).trans hd
      · rw [sum_insert hn, he]
        change 2 ^ (k + 1) + (x - 2 ^ (k + 1)) = x
        omega

theorem twoPow_mul_small_prime {k r : ℕ} (hr : r.Prime) (hne : r ≠ 2)
    (hsmall : r < 2 ^ (k + 1)) : (2 ^ k * r).Pseudoperfect := by
  obtain ⟨s, hs, he⟩ := binarySubset k r hsmall
  let a := ((2 ^ k : ℕ).properDivisors).image (· * r)
  have hnot : ¬ r ∣ 2 ^ k := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  have hdis : Disjoint s a := by
    refine disjoint_left.mpr ?_
    intro x hx ha
    obtain ⟨d, _, rfl⟩ := mem_image.mp ha
    exact hnot ((dvd_mul_left r d).trans (hs _ hx))
  have hg : a.sum id = ((2 ^ k : ℕ).properDivisors).sum id * r := by
    change (∑ d ∈ ((2 ^ k : ℕ).properDivisors).image (· * r), d) =
      (∑ d ∈ (2 ^ k : ℕ).properDivisors, d) * r
    rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hr.pos h), sum_mul]
  have hsum : (∑ d ∈ (2 ^ k : ℕ).divisors, d) + 1 = 2 ^ (k + 1) := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (k + 1)
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, pow_succ] at hsum
  have hproper : ((2 ^ k : ℕ).properDivisors).sum id + 1 = 2 ^ k := by
    change (∑ d ∈ (2 ^ k : ℕ).properDivisors, d) + 1 = 2 ^ k
    omega
  have hlt : 2 ^ k < 2 ^ k * r := by
    simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt (Nat.two_pow_pos k)
  refine ⟨Nat.mul_pos (Nat.two_pow_pos k) hr.pos, s ∪ a, ?_, ?_⟩
  · intro x hx
    rw [Nat.mem_properDivisors]
    rcases mem_union.mp hx with hx | hx
    · exact ⟨dvd_mul_of_dvd_left (hs x hx) r,
        (Nat.le_of_dvd (Nat.two_pow_pos k) (hs x hx)).trans_lt hlt⟩
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      obtain ⟨hdiv, hlt'⟩ := Nat.mem_properDivisors.mp hd
      exact ⟨mul_dvd_mul_right hdiv r, Nat.mul_lt_mul_of_pos_right hlt' hr.pos⟩
  · change (s ∪ a).sum id = _
    rw [sum_union hdis, he, hg]
    calc
      r + ((2 ^ k : ℕ).properDivisors).sum id * r =
          (((2 ^ k : ℕ).properDivisors).sum id + 1) * r := by ring
      _ = 2 ^ k * r := congrArg (fun v : ℕ => v * r) hproper

theorem positive_multiple {m n : ℕ} (hm : m.Pseudoperfect) (hd : m ∣ n)
    (hn : 0 < n) : n.Pseudoperfect := by
  obtain ⟨c, rfl⟩ := hd
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  obtain ⟨_, s, hsub, he⟩ := hm
  refine ⟨hn, s.image (· * c), ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (hsub hd)
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_right hdiv c, Nat.mul_lt_mul_of_pos_right hlt hc⟩
  · rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hc h), ← sum_mul, he]

theorem composite_cofactor {k p q : ℕ} (hp : 0 < p) (hq : 1 < q)
    (hodd : ¬ 2 ∣ q) (hc : ¬ q.Prime) (hsize : q < (2 ^ (k + 1) : ℕ) ^ 2) :
    (2 ^ k * p * q).Pseudoperfect := by
  have hr := Nat.minFac_prime (by omega : q ≠ 1)
  have hne : q.minFac ≠ 2 := fun e => hodd (e ▸ Nat.minFac_dvd q)
  have hsmall : q.minFac < 2 ^ (k + 1) := by
    by_contra! hh
    have hs : (2 ^ (k + 1) : ℕ) ^ 2 ≤ q.minFac ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hh hh
    have hl := Nat.minFac_sq_le_self (by omega : 0 < q) hc
    omega
  have hn : 0 < 2 ^ k * p * q := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos k) hp) (by omega)
  refine positive_multiple (twoPow_mul_small_prime (k := k) hr hne hsmall) ?_ hn
  obtain ⟨s, hs⟩ := Nat.minFac_dvd q
  refine ⟨p * s, ?_⟩
  calc
    2 ^ k * p * q = 2 ^ k * p * (q.minFac * s) := congrArg (fun v => 2 ^ k * p * v) hs
    _ = 2 ^ k * q.minFac * (p * s) := by ring

end W92.Pseudoperfect

namespace W92.FloorPrime

/-- A composite floor partner always yields a sum of distinct proper divisors. -/
theorem pseudoperfect_of_composite_floor {k s u p j b : ℕ}
    (hp : p.Prime) (hs : s + 1 = 2 ^ (k + 1))
    (hu : 0 < u) (hsp : s + u = p) (hj : j + b = s)
    (hb : 2 ≤ b) (hwide : (b + 1) * u ≤ j)
    (heu : u % 2 = 0) (hoj : j % 2 = 1) (hop : p % 2 = 1)
    (hc : ¬ (j * p / u).Prime) : (2 ^ k * p * (j * p / u)).Pseudoperfect := by
  let q := j * p / u
  change (2 ^ k * p * q).Pseudoperfect
  have hqbig : s + 1 < q :=
    (W92.R2Arithmetic.evenFloorPartner hu hsp hj hb hwide heu hoj hop).2.1
  have hqpos : 0 < q := by omega
  by_cases heven : 2 ∣ q
  · have hus : u ≤ s := by
      have hl := Nat.mul_le_mul_right u (show 1 ≤ b + 1 by omega)
      simp only [one_mul] at hl
      omega
    have hp_ne : p ≠ 2 := by omega
    have hp_bound : p < 2 ^ ((k + 1) + 1) := by
      rw [pow_succ 2 (k + 1), ← hs]
      omega
    have hdiv : 2 ^ (k + 1) * p ∣ 2 ^ k * p * q := by
      obtain ⟨v, hv⟩ := heven
      refine ⟨v, ?_⟩
      calc
        2 ^ k * p * q = 2 ^ k * p * (2 * v) := congrArg (fun t : ℕ => 2 ^ k * p * t) hv
        _ = 2 ^ (k + 1) * p * v := by rw [pow_succ]; ring
    exact W92.Pseudoperfect.positive_multiple
      (W92.Pseudoperfect.twoPow_mul_small_prime hp hp_ne hp_bound) hdiv
      (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos k) hp.pos) hqpos)
  · have hsquare : q < (s + 1) ^ 2 := by
      change j * p / u < (s + 1) ^ 2
      apply (Nat.div_lt_iff_lt_mul hu).2
      have hmono : s * s ≤ u * (s * s) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (s * s) (show 1 ≤ u by omega)
      calc
        j * p ≤ s * p := Nat.mul_le_mul_right p (by omega)
        _ = s * s + u * s := by rw [← hsp]; ring
        _ < (s + 1) ^ 2 * u := by nlinarith only [hmono, Nat.zero_le (u * s), hu]
    exact W92.Pseudoperfect.composite_cofactor hp.pos (by omega) heven hc (by simpa only [← hs] using hsquare)

/-- Within the floor family, primality of the second entry is necessary and sufficient. -/
theorem primitiveWeird_iff_prime_floor {k s u p j b : ℕ}
    (hp : p.Prime) (hs : s + 1 = 2 ^ (k + 1))
    (hu : 0 < u) (hsp : s + u = p) (hj : j + b = s)
    (hb : 2 ≤ b) (hwide : (b + 1) * u ≤ j)
    (heu : u % 2 = 0) (hoj : j % 2 = 1) (hop : p % 2 = 1) :
    Erdos470.PrimitiveWeird (2 ^ k * p * (j * p / u)) ↔ (j * p / u).Prime := by
  constructor
  · intro h
    by_contra hc
    exact h.1.2 (pseudoperfect_of_composite_floor hp hs hu hsp hj hb hwide heu hoj hop hc)
  · intro hq
    exact primitiveWeird_of_primePair
      ⟨hp, hq, s, u, j, b, hs, hu, hsp, hj, hb, hwide, heu, hoj, hop, rfl⟩

end W92.FloorPrime
#print "FLEET_AUDIT_bd41e1fbd5a3281b9b2019421e0d2889"
#print axioms _root_.W92.FloorPrime.primitiveWeird_of_primePair
#print "FLEET_AUDIT_0622e9cb2b39a5037cf11e8718a2c4a3"
#print axioms _root_.W92.FloorPrime.infinitude_of_unbounded_primePairs
#print "FLEET_AUDIT_4144931875642a1f7263ce3662eecf33"
#print axioms _root_.W92.Pseudoperfect.twoPow_mul_small_prime
#print "FLEET_AUDIT_b40765e472d26da8b03d7f210d33e3cc"
#print axioms _root_.W92.Pseudoperfect.positive_multiple
#print "FLEET_AUDIT_462e36bc4bd85122c74e228fadf4e683"
#print axioms _root_.W92.Pseudoperfect.composite_cofactor
#print "FLEET_AUDIT_7ab80f962c92d1f0d2dc05a9f228a8fa"
#print axioms _root_.W92.FloorPrime.pseudoperfect_of_composite_floor
#print "FLEET_AUDIT_8a347a046a364d2fc87d79f69a05af45"
#print axioms _root_.W92.FloorPrime.primitiveWeird_iff_prime_floor
