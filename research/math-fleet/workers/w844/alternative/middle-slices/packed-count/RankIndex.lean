import OMAReductions.W844PackedRankWord
import OMAReductions.W844PackedShared

/-! Prefix ranks of one bounded sieve mask. The five field merges and one
small division are shared across every query on that mask. Each query reads
one suffix field and at most 31 residual bits. -/

namespace W844.PackedCount.RankWord

private theorem append_digits (w m n z : ℕ) :
    digitSum w (m+n) z = digitSum w m z + digitSum w n (z/(2^w)^m) := by
  induction m generalizing z with
  | zero => simp [digitSum]
  | succ m ih =>
    rw [Nat.succ_add, digitSum, ih, digitSum, Nat.div_div_eq_div_mul, pow_succ' (2^w) m,
      Nat.add_assoc]

private theorem pair_prefix {w : ℕ} (hw : 0 < w) (n m z : ℕ) (hm : m ≤ n) :
    digitSum (w+w) m (pair w n z) = digitSum w (2*m) z := by
  induction m generalizing n z with
  | zero => rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have ht := fieldSum_lt hw z
      have hp : 2^w * 2^w = 2^(w+w) := (pow_add _ _ _).symm
      rw [show 2*(m+1) = 2*m+2 by omega]
      change pair w (n+1) z % 2^(w+w) + digitSum (w+w) m (pair w (n+1) z / 2^(w+w)) =
        z % 2^w + ((z/2^w) % 2^w + digitSum w (2*m) (z/2^w/2^w))
      rw [pair_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, Nat.zero_add,
        ih n _ (by omega), Nat.div_div_eq_div_mul, hp]
      simp only [fieldSum, Nat.add_assoc]

private theorem shared_prefix (k j z : ℕ) (hj : j ≤ k) :
    digitSum 32 j (shared32 k z) = digitSum 1 (32*j) z := by
  rw [shared_eq]
  unfold packed32
  simp only [fastPair_eq]
  rw [pair_prefix (w := 16) (by decide) k j _ hj,
    pair_prefix (w := 8) (by decide) (2*k) (2*j) _ (by omega),
    show 2*(2*j) = 4*j by omega, pair_prefix (w := 4) (by decide) (4*k) (4*j) _ (by omega),
    show 2*(4*j) = 8*j by omega, pair_prefix (w := 2) (by decide) (8*k) (8*j) _ (by omega),
    show 2*(8*j) = 16*j by omega, pair_prefix (w := 1) (by decide) (16*k) (16*j) _ (by omega),
    show 2*(16*j) = 32*j by omega]

structure Index where
  suffixes : ℕ
  total : ℕ

def index (k z : ℕ) : Index :=
  let packed := shared32 k z
  ⟨packed/4294967295, packed%4294967295⟩

def complete (table : Index) : ℕ → ℕ
  | 0 => 0
  | j+1 => table.total - (table.suffixes >>> (32*j)) % 4294967296

theorem complete_eq (k j z : ℕ) (hj : j ≤ k) (size : 32*k < 4294967295) :
    complete (index k z) j = digitSum 1 (32*j) z := by
  rw [← shared_prefix k j z hj]
  let b := shared32 k z
  have hz : b < (2^32)^k := by
    change shared32 k z < _
    rw [shared_eq]
    unfold packed32
    rw [fastPair_eq]
    exact pair_bound (w := 16) (by decide) k _
  have small : digitSum 32 k b < 2^32-1 := by
    change digitSum 32 k (shared32 k z) < _
    rw [shared_prefix k k z le_rfl, bit_sum]
    have bound : (∑ i ∈ Finset.range (32*k), (z.testBit i).toNat) ≤ 32*k := by
      calc
        _ ≤ ∑ _i ∈ Finset.range (32*k), 1 :=
          Finset.sum_le_sum fun i _ => by cases z.testBit i <;> decide
        _ = _ := by simp
    exact bound.trans_lt size
  cases j with
  | zero => rfl
  | succ i =>
    have total : b%(2^32-1) = digitSum 32 k b :=
      Eq.trans (digits_mod (by decide : 0 < 32) k b hz) (Nat.mod_eq_of_lt small)
    have suffix := quotient_suffix (by decide : 0 < 32) k i b (by omega) hz small
    have split := append_digits 32 (i+1) (k-(i+1)) b
    rw [show i+1+(k-(i+1))=k by omega] at split
    change b%(2^32-1) - ((b/(2^32-1)) >>> (32*i))%(2^32) = digitSum 32 (i+1) b
    rw [Nat.shiftRight_eq_div_pow, pow_mul, total, suffix, split]
    omega

/-- Number of set bits at indices strictly below n in the original sieve. -/
def rank (table : Index) (z n : ℕ) : ℕ :=
  let blocks := n/32
  complete table blocks + digitSum 1 (n%32) (z >>> (32*blocks))

theorem rank_eq (k z n : ℕ) (cover : n ≤ 32*k) (size : 32*k < 4294967295) :
    rank (index k z) z n = ∑ i ∈ Finset.range n, (z.testBit i).toNat := by
  rw [← bit_sum]
  change complete (index k z) (n/32) + digitSum 1 (n%32) (z >>> (32*(n/32))) = digitSum 1 n z
  rw [complete_eq k (n/32) z (by omega) size, Nat.shiftRight_eq_div_pow]
  have split := append_digits 1 (32*(n/32)) (n%32) z
  rw [show 32*(n/32) + n%32 = n by omega] at split
  simpa only [pow_one] using split.symm

end W844.PackedCount.RankWord

#print axioms W844.PackedCount.RankWord.complete_eq
#print axioms W844.PackedCount.RankWord.rank_eq
