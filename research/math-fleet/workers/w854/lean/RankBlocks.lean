import SegmentDonor

/-!
# Simultaneous prime-rank certificates inside a segmented sieve block

The segmented sieve, bit population count and Legendre identity are due to
@tushargupta-hy. The W854 certificate computes every requested strict rank
from a common sieved bitmap and a kernel-checked previous boundary.
-/

namespace W854.RankBlocks

open H2Masks H2SegT H2Pop H1P2E H2TargetRank

/-- Check all odd-prefix cutoffs and their prescribed cumulative counts. -/
noncomputable def validRows (size mask base : ℕ) (queries : List (ℕ × ℕ)) : Bool :=
  queries.all fun q => decide (q.1 ≤ size) &&
    decide (base + ecnt (mask &&& (2 ^ q.1 - 1)) q.1 = q.2)

theorem readBlock {k start size base : ℕ} {primes : List ℕ}
    (valid : PrimeList (k - 1) primes) (hk : 3 ≤ k) (small : size ≤ 524286)
    (anchor : Fc k start = base) {queries : List (ℕ × ℕ)}
    (checked : validRows size (segTab start size primes) base queries = true)
    (q : ℕ × ℕ) (present : q ∈ queries) : Fc k (start + q.1) = q.2 := by
  have both := List.all_eq_true.mp checked q present
  change (decide (q.1 ≤ size) &&
    decide (base + ecnt (segTab start size primes &&& (2 ^ q.1 - 1)) q.1 = q.2)) = true at both
  simp only [Bool.and_eq_true, decide_eq_true_eq] at both
  obtain ⟨within, value⟩ := both
  rw [Nat.and_two_pow_sub_one_eq_mod,
      ecnt_spec (N := size) (Nat.mod_lt _ (Nat.two_pow_pos _)) (within.trans small) within] at value
  rw [Fc_exact (A := start) (S := size) (t := q.1) (Y := k) valid hk (Or.inl rfl) within, anchor]
  exact value

theorem strictRank {k arg r n : ℕ} (hk : 3 ≤ k) (pos : 0 < arg)
    (upper : arg - 1 < k ^ 2) (lower : k ≤ arg) (hf : Fc k (arg / 2) = r)
    (hp : Nat.primeCounting (k - 1) = n) : Nat.primeCounting' arg = r + n - 1 := by
  rw [← Nat.primeCounting_sub_one]
  exact pi_from_fc (z := arg - 1) (k := k) hk upper (by omega) (by congr 1 <;> omega)
    rfl hf hp

end W854.RankBlocks

#print axioms W854.RankBlocks.readBlock
#print axioms W854.RankBlocks.strictRank
