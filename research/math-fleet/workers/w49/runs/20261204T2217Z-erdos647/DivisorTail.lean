import FormalConjectures.ErdosProblems.«647»

/-!
# Short and coprimality-sensitive verification windows for Erdős 647

The sixth-power envelope and the local-to-global bounding argument follow the
public proof of `Erdos647.erdos_647.R1.H1`, Git blob
`a7a10348a0380b8103979df4f6b6510ccf555030` in lefttosolve2/open-math-agents.
The seventh-power optimum, simultaneous cutoffs, and coprime multiplier test
are the present result. No witness with endpoint greater than 24 is supplied.
-/

open scoped BigOperators
open ArithmeticFunction.sigma

namespace W49.Erdos647Tail
namespace Sixth
private def peak (p : ℕ) : ℕ :=
  if p < 64 then
    match p with
    | 2 => 8
    | 3 => 4
    | 5 => 3
    | 7 | 11 => 2
    | _ => 1
  else 0

private def smallPrimes : Finset ℕ := (Finset.range 64).filter Nat.Prime

private theorem smallExponents :
    ∀ p : Fin 64, p.val.Prime → ∀ a : Fin 9,
      (a.val + 1) ^ 6 * p.val ^ peak p.val ≤
        (peak p.val + 1) ^ 6 * p.val ^ a.val := by
  decide

-- From exponent eight onward, the numerator grows by at most the smallest prime.
private theorem tailStep (a : ℕ) (ha : 8 ≤ a) :
    (a + 2) ^ 6 ≤ (a + 1) ^ 6 * 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  ring_nf
  omega

private theorem localBound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ 6 * p ^ peak p ≤ (peak p + 1) ^ 6 * p ^ a := by
  by_cases hsmall : p < 64
  · induction a with
    | zero => exact smallExponents ⟨p, hsmall⟩ hp 0
    | succ a ih =>
      by_cases ha : a < 8
      · exact smallExponents ⟨p, hsmall⟩ hp ⟨a + 1, by omega⟩
      · calc
          (a + 2) ^ 6 * p ^ peak p
              ≤ ((a + 1) ^ 6 * 2) * p ^ peak p :=
                Nat.mul_le_mul_right _ (tailStep a (by omega))
          _ = ((a + 1) ^ 6 * p ^ peak p) * 2 := mul_right_comm _ _ _
          _ ≤ ((a + 1) ^ 6 * p ^ peak p) * p := Nat.mul_le_mul_left _ hp.two_le
          _ ≤ _ := by simpa only [pow_succ, mul_assoc] using Nat.mul_le_mul_right p ih
  · have hlarge : 2 ^ 6 ≤ p := by omega
    simp only [peak, if_neg hsmall, pow_zero, zero_add, one_pow, one_mul, mul_one]
    calc
      (a + 1) ^ 6 ≤ (2 ^ a) ^ 6 := Nat.pow_le_pow_left a.lt_two_pow_self 6
      _ = (2 ^ 6) ^ a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ p ^ a := Nat.pow_le_pow_left hlarge a

private theorem extendProduct {s t : Finset ℕ} (hst : s ⊆ t) {e : ℕ → ℕ}
    (he : ∀ p ∈ t, p ∉ s → e p = 0) (g : ℕ → ℕ → ℕ) (hg : ∀ p, g p 0 = 1) :
    (∏ p ∈ t, g p (e p)) = ∏ p ∈ s, g p (e p) :=
  (Finset.prod_subset hst (fun p hp hps => by rw [he p hp hps, hg])).symm

private theorem peakDivisors : (∏ p ∈ smallPrimes, (peak p + 1)) = 13271040 := by
  decide

private theorem peakNumber : (∏ p ∈ smallPrimes, p ^ peak p) = 780296143507862696557498656000 := by
  decide

/-- The optimal bound for the sixth power of the divisor count, with denominators cleared. -/
theorem sharpBound (m : ℕ) :
    (σ 0 m) ^ 6 * 780296143507862696557498656000 ≤ 13271040 ^ 6 * m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  let s := m.primeFactors ∪ smallPrimes
  have hs {p : ℕ} (hp : p ∈ s) : p.Prime := by
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact (Finset.mem_filter.mp h).2
  have hfactor {p : ℕ} (_ : p ∈ s) (hp : p ∉ m.primeFactors) : m.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp hp
  have hpeak {p : ℕ} (hp : p ∈ s) (hn : p ∉ smallPrimes) : peak p = 0 := by
    have h64 : ¬ p < 64 := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hs hp⟩)
    simp [peak, h64]
  have em := extendProduct (e := m.factorization) (t := s) Finset.subset_union_left
    (fun _ => hfactor)
  have ep := extendProduct (e := peak) (t := s) Finset.subset_union_right (fun _ => hpeak)
  have h := Finset.prod_le_prod' (s := s)
    (fun p hp => localBound (hs hp) (m.factorization p))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow] at h
  rw [em (fun _ a => a + 1) (fun _ => rfl), ep (· ^ ·) (fun _ => pow_zero _),
    ep (fun _ a => a + 1) (fun _ => rfl), em (· ^ ·) (fun _ => pow_zero _)] at h
  simpa only [← Nat.card_divisors hm, ← ArithmeticFunction.sigma_zero_apply,
    ← Nat.prod_primeFactors_pow_factorization hm, peakNumber, peakDivisors] using h

theorem uniform (m : ℕ) : (σ 0 m) ^ 6 ≤ 139 ^ 6 * m := by
  have hc : 13271040 ^ 6 ≤ 139 ^ 6 * 780296143507862696557498656000 := by decide
  apply le_of_mul_le_mul_right _ (by decide : 0 < (780296143507862696557498656000 : ℕ))
  exact (sharpBound m).trans
    (by simpa only [mul_right_comm] using Nat.mul_le_mul_right m hc)

end Sixth
namespace Seventh
private def peak (p : ℕ) : ℕ :=
  if p < 128 then
    match p with
    | 2 => 9
    | 3 => 5
    | 5 | 7 => 3
    | 11 | 13 | 17 => 2
    | _ => 1
  else 0

private def smallPrimes : Finset ℕ := (Finset.range 128).filter Nat.Prime

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
private theorem smallExponents :
    ∀ p : Fin 128, p.val.Prime → ∀ a : Fin 10,
      (a.val + 1) ^ 7 * p.val ^ peak p.val ≤
        (peak p.val + 1) ^ 7 * p.val ^ a.val := by
  decide

-- From exponent nine onward, the numerator grows by at most the smallest prime.
private theorem tailStep (a : ℕ) (ha : 9 ≤ a) :
    (a + 2) ^ 7 ≤ (a + 1) ^ 7 * 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  ring_nf
  omega

private theorem localBound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ 7 * p ^ peak p ≤ (peak p + 1) ^ 7 * p ^ a := by
  by_cases hsmall : p < 128
  · induction a with
    | zero => exact smallExponents ⟨p, hsmall⟩ hp 0
    | succ a ih =>
      by_cases ha : a < 9
      · exact smallExponents ⟨p, hsmall⟩ hp ⟨a + 1, by omega⟩
      · calc
          (a + 2) ^ 7 * p ^ peak p
              ≤ ((a + 1) ^ 7 * 2) * p ^ peak p :=
                Nat.mul_le_mul_right _ (tailStep a (by omega))
          _ = ((a + 1) ^ 7 * p ^ peak p) * 2 := mul_right_comm _ _ _
          _ ≤ ((a + 1) ^ 7 * p ^ peak p) * p := Nat.mul_le_mul_left _ hp.two_le
          _ ≤ _ := by simpa only [pow_succ, mul_assoc] using Nat.mul_le_mul_right p ih
  · have hlarge : 2 ^ 7 ≤ p := by omega
    simp only [peak, if_neg hsmall, pow_zero, zero_add, one_pow, one_mul, mul_one]
    calc
      (a + 1) ^ 7 ≤ (2 ^ a) ^ 7 := Nat.pow_le_pow_left a.lt_two_pow_self 7
      _ = (2 ^ 7) ^ a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ p ^ a := Nat.pow_le_pow_left hlarge a

private theorem extendProduct {s t : Finset ℕ} (hst : s ⊆ t) {e : ℕ → ℕ}
    (he : ∀ p ∈ t, p ∉ s → e p = 0) (g : ℕ → ℕ → ℕ) (hg : ∀ p, g p 0 = 1) :
    (∏ p ∈ t, g p (e p)) = ∏ p ∈ s, g p (e p) :=
  (Finset.prod_subset hst (fun p hp hps => by rw [he p hp hps, hg])).symm

set_option maxRecDepth 16000 in
private theorem peakDivisors : (∏ p ∈ smallPrimes, (peak p + 1)) = 434865438720 := by
  decide

set_option maxRecDepth 16000 in
private theorem peakNumber : (∏ p ∈ smallPrimes, p ^ peak p) = 247899128073275948560051200231228551175691632580942972608000 := by
  decide

/-- The optimal bound for the seventh power of the divisor count, with denominators cleared. -/
theorem sharpBound (m : ℕ) :
    (σ 0 m) ^ 7 * 247899128073275948560051200231228551175691632580942972608000 ≤ 434865438720 ^ 7 * m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  let s := m.primeFactors ∪ smallPrimes
  have hs {p : ℕ} (hp : p ∈ s) : p.Prime := by
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact (Finset.mem_filter.mp h).2
  have hfactor {p : ℕ} (_ : p ∈ s) (hp : p ∉ m.primeFactors) : m.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp hp
  have hpeak {p : ℕ} (hp : p ∈ s) (hn : p ∉ smallPrimes) : peak p = 0 := by
    have h128 : ¬ p < 128 := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hs hp⟩)
    simp [peak, h128]
  have em := extendProduct (e := m.factorization) (t := s) Finset.subset_union_left
    (fun _ => hfactor)
  have ep := extendProduct (e := peak) (t := s) Finset.subset_union_right (fun _ => hpeak)
  have h := Finset.prod_le_prod' (s := s)
    (fun p hp => localBound (hs hp) (m.factorization p))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow] at h
  rw [em (fun _ a => a + 1) (fun _ => rfl), ep (· ^ ·) (fun _ => pow_zero _),
    ep (fun _ a => a + 1) (fun _ => rfl), em (· ^ ·) (fun _ => pow_zero _)] at h
  simpa only [← Nat.card_divisors hm, ← ArithmeticFunction.sigma_zero_apply,
    ← Nat.prod_primeFactors_pow_factorization hm, peakNumber, peakDivisors] using h

/-- A simple integer ceiling for the optimal seventh-power coefficient. -/
theorem uniform (m : ℕ) : (σ 0 m) ^ 7 ≤ 1424 ^ 7 * m := by
  have hc : 434865438720 ^ 7 ≤
      1424 ^ 7 * 247899128073275948560051200231228551175691632580942972608000 := by decide
  apply le_of_mul_le_mul_right _
    (by decide : 0 < (247899128073275948560051200231228551175691632580942972608000 : ℕ))
  exact (sharpBound m).trans
    (by simpa only [mul_right_comm] using Nat.mul_le_mul_right m hc)

end Seventh

/-- Amplify the sixth-power estimate at a predecessor by a coprime multiplier. -/
theorem inflated_sixth {m q : ℕ} (cop : m.Coprime q) :
    (σ 0 m * σ 0 q) ^ 6 ≤ 139 ^ 6 * (m * q) := by
  have fact : σ 0 (m * q) = σ 0 m * σ 0 q := by
    simpa only [ArithmeticFunction.sigma_zero_apply] using cop.card_divisors_mul
  simpa only [fact] using Sixth.uniform (m*q)

/-- Every predecessor coprime to 256, equivalently every odd one, has the
smaller integral sixth-root coefficient 39. -/
theorem odd_sixth {m : ℕ} (cop : m.Coprime 256) :
    (σ 0 m) ^ 6 ≤ 39 ^ 6 * m := by
  have h := inflated_sixth cop
  have h256 : σ 0 256 = 9 := by rw [ArithmeticFunction.sigma_zero_apply]; decide
  rw [h256, mul_pow] at h
  have c : 139 ^ 6 * 256 ≤ (39 : ℕ) ^ 6 * 9 ^ 6 := by decide
  apply le_of_mul_le_mul_right _ (by decide : 0 < (9 : ℕ)^6)
  calc
    (σ 0 m) ^ 6 * 9 ^ 6 ≤ 139 ^ 6 * (m * 256) := h
    _ = (139 ^ 6 * 256) * m := by ac_rfl
    _ ≤ (39 ^ 6 * 9 ^ 6) * m := Nat.mul_le_mul_right m c
    _ = (39 ^ 6 * m) * 9 ^ 6 := by ac_rfl

/-- The candidate-specific condition appearing under the existential quantifier. -/
def Good (n : ℕ) : Prop := (⨆ m : Fin n, (m : ℕ) + σ 0 (m : ℕ)) ≤ n + 2

/-- Equivalence for a wheel of caller-selected multipliers. All cutoffs involve
only arithmetic and the divisor count of the multiplier. A single cutoff
failure certifies the inequality at that shift without factoring `n - k`. -/
theorem good_iff_test_window (n : ℕ) (Q : ℕ → ℕ)
    (cop : ∀ k, 0 < k → k ≤ n → (n-k).Coprime (Q k)) :
    Good n ↔ ∀ k : ℕ, 0 < k → k ≤ n →
      ((k+3) * σ 0 (Q k)) ^ 6 ≤ 139 ^ 6 * ((n-k) * Q k) →
      (k+3) ^ 7 * 247899128073275948560051200231228551175691632580942972608000 ≤
        434865438720 ^ 7 * (n-k) → σ 0 (n-k) ≤ k + 2 := by
  rw [Good, ciSup_le_iff' (Set.finite_range _).bddAbove]
  constructor
  · intro h k hk hkn _ _
    have hm := h ⟨n-k, by omega⟩
    change n-k + σ 0 (n-k) ≤ n+2 at hm
    omega
  · intro tests m
    change (m : ℕ) + σ 0 (m : ℕ) ≤ n + 2
    have hm := m.isLt
    let k := n - (m : ℕ)
    have hk : 0 < k := Nat.sub_pos_of_lt hm
    have hkn : k ≤ n := Nat.sub_le _ _
    have hb : n-k = (m : ℕ) := by dsimp [k]; omega
    by_contra! bad
    have fail : k+3 ≤ σ 0 (n-k) := by rw [hb]; dsimp [k]; omega
    have h6 := (Nat.pow_le_pow_left (Nat.mul_le_mul_right (σ 0 (Q k)) fail) 6).trans
      (inflated_sixth (cop k hk hkn))
    have h7 := (Nat.mul_le_mul_right 247899128073275948560051200231228551175691632580942972608000
      (Nat.pow_le_pow_left fail 7)).trans (Seventh.sharpBound (n-k))
    have chosen := tests k hk hkn h6 h7
    omega

/-- One endpoint can be checked by a prefix alone. Take any `B` for which
`(B+4)^7 * peakNumber > peakDivisors^7 * n`. The first omitted shift
is `B+1`, whose failing divisor count would be at least `B+4`. -/
theorem good_iff_prefix (n B : ℕ)
    (cut : 434865438720 ^ 7 * n <
      (B+4)^7 * 247899128073275948560051200231228551175691632580942972608000) :
    Good n ↔ ∀ k : ℕ, 0 < k → k ≤ n → k ≤ B → σ 0 (n-k) ≤ k + 2 := by
  constructor
  · intro good k hk hkn _
    rw [Good, ciSup_le_iff' (Set.finite_range _).bddAbove] at good
    have bound := good ⟨n-k, by omega⟩
    change n-k + σ 0 (n-k) ≤ n+2 at bound
    omega
  · intro checked
    apply (good_iff_test_window n (fun _ => 1) (by simp)).mpr
    intro k hk hkn _ h7
    apply checked k hk hkn
    by_contra! late
    have mono := Nat.pow_le_pow_left (show B+4 ≤ k+3 by omega) 7
    have lower := Nat.mul_le_mul_right
      247899128073275948560051200231228551175691632580942972608000 mono
    have upper := Nat.mul_le_mul_left (434865438720^7) (Nat.sub_le n k)
    exact (not_le_of_gt cut) ((lower.trans h7).trans upper)

#print axioms Seventh.sharpBound
#print axioms Seventh.uniform
#print axioms inflated_sixth
#print axioms odd_sixth
#print axioms good_iff_test_window
#print axioms good_iff_prefix

end W49.Erdos647Tail
