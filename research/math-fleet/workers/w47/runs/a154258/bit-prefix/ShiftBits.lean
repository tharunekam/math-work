module

prelude
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.List.Lemmas
import Init.RCases

@[expose] public section

namespace A154258.Bits

/-- Bit n is present when one listed shift can be subtracted to reach P. -/
def shiftedUnion (P : Nat) : List Nat → Nat
  | [] => 0
  | u::us => (P <<< u) ||| shiftedUnion P us

theorem witness_of_shiftedUnion {P n : Nat} {us : List Nat}
    (h : (shiftedUnion P us).testBit n = true) :
    ∃ u ∈ us, u ≤ n ∧ P.testBit (n-u) = true := by
  induction us with
  | nil => simp [shiftedUnion] at h
  | cons u us ih =>
    simp only [shiftedUnion, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨u,by simp,h⟩
    · obtain ⟨v,hv,hvn,hp⟩ := ih h
      exact ⟨v,by simp [hv],hvn,hp⟩

/-- Equality of two finite bitsets supplies coverage at all positions in [lo,hi]. -/
theorem interval_bits {lo hi n V : Nat}
    (h : ((V ||| (2^lo-1)) &&& (2^(hi+1)-1)) = 2^(hi+1)-1)
    (hl : lo ≤ n) (hh : n ≤ hi) : V.testBit n = true := by
  have he := congrArg (fun x : Nat => x.testBit n) h
  have h₁ : ¬ n < lo := Nat.not_lt.mpr hl
  have h₂ : n < hi+1 := Nat.lt_succ_of_le hh
  simpa [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, h₁, h₂] using he

/-- Every jointly marked bit of P and a factor mask is forced to be at q. -/
theorem only_factor_bit {P mask q p : Nat}
    (h : ((P &&& mask) ||| 2^q) = 2^q) (hP : P.testBit p = true)
    (hm : mask.testBit p = true) : q=p := by
  have he := congrArg (fun x : Nat => x.testBit p) h
  simpa [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, hP, hm] using he.symm

end A154258.Bits

#print axioms A154258.Bits.witness_of_shiftedUnion
#print axioms A154258.Bits.interval_bits
#print axioms A154258.Bits.only_factor_bit
