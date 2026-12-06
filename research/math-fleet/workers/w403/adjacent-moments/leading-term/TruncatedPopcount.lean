import Mathlib.Data.Nat.BitIndices

/-!
The cutoff estimate is used in W403's sorted-support argument. The registered
adjacent-support target is due to @kamijyojapan; @RoaringRagnar supplied the
factorial-moment subset formulation. All bit-index facts below use Mathlib's
`Nat.bitIndices` API.
-/

namespace AdjacentMoments.NarrowPrefix

/-- The number of occupied binary positions in a natural number. -/
def count (n : Nat) : Nat := n.bitIndices.length

private theorem count_zero : count 0 = 0 := by simp [count]

private theorem count_double (n : Nat) : count (2*n) = count n := by
  simp [count]

private theorem count_double_succ (n : Nat) : count (2*n+1) = count n+1 := by
  simp [count]

private theorem count_succ_le (n : Nat) : count (n+1) ≤ count n+1 := by
  induction n using Nat.binaryRec with
  | zero => simp [count]
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, count_double_succ, count_double]
    | true =>
      rw [Nat.bit_true, show 2*n+1+1 = 2*(n+1) by omega,
        count_double, count_double_succ]
      omega

/-- Carrying two binary digits can only lower the total number of marks. -/
theorem count_add (a b : Nat) : count (a+b) ≤ count a + count b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp [count_zero]
  | bit c a ih =>
    have half : ∃ v : Nat, b = 2*v ∨ b = 2*v+1 := ⟨b/2, by omega⟩
    rcases half with ⟨v, rfl | rfl⟩
    · cases c with
      | false =>
        rw [Nat.bit_false, show 2*a+2*v=2*(a+v) by omega]
        simpa only [count_double] using ih v
      | true =>
        rw [Nat.bit_true, show 2*a+1+2*v=2*(a+v)+1 by omega,
          count_double_succ, count_double_succ, count_double]
        have lower := ih v
        omega
    · cases c with
      | false =>
        rw [Nat.bit_false, show 2*a+(2*v+1)=2*(a+v)+1 by omega,
          count_double_succ, count_double, count_double_succ]
        have lower := ih v
        omega
      | true =>
        rw [Nat.bit_true, show 2*a+1+(2*v+1)=2*(a+v+1) by omega,
          count_double, count_double_succ, count_double_succ]
        have lower := ih v
        have carry := count_succ_le (a+v)
        omega

theorem count_triple (n : Nat) : count (3*n) ≤ 2*count n := by
  have bound := count_add n (2*n)
  rw [count_double] at bound
  rw [show 3*n=n+2*n by omega]
  omega

theorem count_truncate (n k : Nat) : count (n % 2^k) ≤ count n := by
  apply List.Nodup.length_le_of_subset Nat.bitIndices_nodup
  intro i hi
  have bit := Nat.mem_bitIndices.mp hi
  by_cases small : i < k
  · apply Nat.mem_bitIndices.mpr
    simpa [Nat.testBit_mod_two_pow, small] using bit
  · simp [Nat.testBit_mod_two_pow, small] at bit

/-- The marks below a cut coming from three times a mask are at most twice
the number of input marks below the very same cut. -/
theorem truncated_triple_count (n k : Nat) :
    ((3*n) % 2^k).bitIndices.length ≤ 2*(n % 2^k).bitIndices.length := by
  change count ((3*n) % 2^k) ≤ 2*count (n % 2^k)
  have truncated : (3*n) % 2^k = (3*(n % 2^k)) % 2^k := by
    calc
      (3*n) % 2^k = ((3 % 2^k)*(n % 2^k)) % 2^k := Nat.mul_mod _ _ _
      _ = ((3 % 2^k)*((n % 2^k) % 2^k)) % 2^k := by rw [Nat.mod_mod]
      _ = (3*(n % 2^k)) % 2^k := (Nat.mul_mod _ _ _).symm
  rw [truncated]
  exact (count_truncate _ _).trans (count_triple _)

#print axioms count_add
#print axioms truncated_triple_count
end AdjacentMoments.NarrowPrefix
