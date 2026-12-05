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
  | zero => have z : m=0 := by simpa only [Nat.pow_zero,Nat.lt_one_iff] using bound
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

/-- Converse to FrontierSearch.at_bit for masks that fit the binary tree. -/
theorem binary (p : Nat → Bool) (d lo m : Nat)
    (bounded : ∀i,2^d≤i → m.testBit i=false) (ok : ∀i,m.testBit i=true → p (lo+i)=true) :
    allBits p d lo m=true := by
  induction d generalizing lo m with
  | zero =>
    by_cases z : m=0
    · simp [allBits,z]
    · have mark : m.testBit 0=true := by
        cases h : m.testBit 0 with
        | true => rfl
        | false =>
          exfalso; apply z
          apply Nat.eq_of_testBit_eq
          intro i
          by_cases eq : i=0
          · subst i; simpa only [Nat.zero_testBit] using h
          · simpa only [Nat.zero_testBit] using bounded i (by simp only [Nat.pow_zero]; omega)
      simpa only [allBits,if_neg z,Nat.add_zero] using ok 0 mark
  | succ d ih =>
    by_cases z : m=0
    · simp [allBits,z]
    · rw [allBits,if_neg z]
      let h := 2^d
      apply Bool.and_eq_true_iff.mpr
      constructor
      · apply ih
        · intro i ge; simp [Nat.testBit_mod_two_pow,show ¬i<2^d by omega]
        · intro i hit; rw [Nat.testBit_mod_two_pow] at hit
          exact ok i (Bool.and_eq_true_iff.mp hit).2
      · apply ih
        · intro i ge
          rw [Nat.testBit_shiftRight]
          apply bounded
          rw [Nat.pow_succ]; omega
        · intro i hit; rw [Nat.testBit_shiftRight] at hit
          simpa only [Nat.add_assoc] using ok (2^d+i) hit

end Erdos41.FrontierSparseBits
#print axioms Erdos41.FrontierSparseBits.at_bit
#print axioms Erdos41.FrontierSparseBits.of_bits
#print axioms Erdos41.FrontierSparseBits.binary
