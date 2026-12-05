module
prelude
public import FrontierSearch
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section
namespace Erdos41.FrontierSparseBits
open FrontierSearch

/-- Visit the largest set bit and remove it. Empty masks return at once.
With k available bits the fuel k suffices for every input below 2^k. -/
def all (p : Nat → Bool) : Nat → Nat → Bool
  | 0,m => decide (m=0)
  | k+1,m => if m=0 then true else
      let j := m.log2
      p j && all p k (m % 2^j)

theorem at_bit (p : Nat → Bool) (k m i : Nat) (yes : all p k m=true) (bit : m.testBit i=true) : p i=true := by
  have nz : m≠0 := by rintro rfl; simp at bit
  induction k generalizing m i with
  | zero => have z : m=0 := of_decide_eq_true yes; exact False.elim (nz z)
  | succ k ih =>
    have two := Bool.and_eq_true_iff.mp (by simpa only [all,if_neg nz] using yes)
    by_cases eq : i=m.log2
    · simpa only [eq] using two.1
    · have small : i<m.log2 := by
        apply Classical.byContradiction; intro no
        have up := Nat.pow_le_pow_right (by decide : 0<2) (show m.log2+1≤i by omega)
        have absent := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=m)) up)
        rw [absent] at bit; contradiction
      have mark : (m%2^m.log2).testBit i=true := by simp [Nat.testBit_mod_two_pow,small,bit]
      exact ih _ i two.2 mark (by rintro z; simp [z] at mark)

theorem of_bits (p : Nat → Bool) (k m : Nat) (bound : m<2^k)
    (ok : ∀i,m.testBit i=true → p i=true) : all p k m=true := by
  induction k generalizing m with
  | zero =>
    have z : m=0 := by simpa only [Nat.pow_zero,Nat.lt_one_iff] using bound
    simp [all,z]
  | succ k ih =>
    by_cases z : m=0
    · simp [all,z]
    · rw [all,if_neg z]
      apply Bool.and_eq_true_iff.mpr
      have j := (Nat.log2_lt z).mpr bound
      have smaller := Nat.mod_lt m (show 0<2^m.log2 from Nat.pow_pos (by decide))
      refine ⟨ok _ (Nat.testBit_log2 z),ih _ (Nat.lt_of_lt_of_le smaller
        (Nat.pow_le_pow_right (by decide : 0<2) (show m.log2≤k by omega))) ?_⟩
      intro i hi
      rw [Nat.testBit_mod_two_pow] at hi
      exact ok _ (Bool.and_eq_true_iff.mp hi).2

end Erdos41.FrontierSparseBits
#print axioms Erdos41.FrontierSparseBits.at_bit
#print axioms Erdos41.FrontierSparseBits.of_bits
