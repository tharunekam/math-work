module
public import WideWordCount

@[expose] public section
namespace W844.PackedWordLanes
open W844.PrefixPlaneSums

private theorem slide (x a b : Nat) :
    rank x (a+b) = rank x a + rank (x >>> a) b := by
  induction b with
  | zero => simp [rank]
  | succ b ih =>
    change rank x (a+b) + (x.testBit (a+b)).toNat =
      rank x a + (rank (x >>> a) b + ((x >>> a).testBit b).toNat)
    rw [ih, Nat.testBit_shiftRight, Nat.add_assoc]

private theorem mod_prefix (x m n : Nat) (h : m ≤ n) :
    rank (x % 2^n) m = rank x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : m < n := by omega
    simp [rank, ih (by omega), Nat.testBit_mod_two_pow, hm]

private theorem rank_bound (x m : Nat) : rank x m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    unfold rank
    cases x.testBit m <;> simp_all [Bool.toNat] <;> omega

private theorem rank_padded (x m k : Nat) (small : x < 2^m) (size : m ≤ k) :
    rank x k = rank x m := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le size
  rw [slide]
  have shifted : x >>> m = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt small
  rw [shifted, rank_zero, Nat.add_zero]

theorem wordTotal_rank (all : Valid 0 65536) (m x : Nat) :
    wordTotal m x = rank x (16*m) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [wordTotal, all (x%65536) (Nat.zero_le _) (Nat.mod_lt _ (by decide)), ih]
    have h := slide x 16 (16*m)
    rw [show 16*(m+1) = 16+16*m by omega, h]
    have lower := mod_prefix x 16 16 (Nat.le_refl _)
    change rank (x % 65536) 16 = rank x 16 at lower
    rw [lower, Nat.shiftRight_eq_div_pow]

/-- For a canonical window below 65,535 bits, residue modulo 65,535
recovers the exact population, including a partially filled upper word. -/
theorem packed_rank (all : Valid 0 65536) (n x : Nat)
    (cap : n < 65535) (small : x < 2^n) :
    collectWide ((n+15)/16) x % 65535 = rank x n := by
  rw [collectWide_mod, wordTotal_rank all, rank_padded x n _ small (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (rank_bound x n) cap)

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.wordTotal_rank
#print axioms W844.PackedWordLanes.packed_rank
