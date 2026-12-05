import C00PrimitiveGuard
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Dvd
import Init.Data.Bool

namespace VegaRayPolicies.MaskBits

theorem primitive_bit (m i : Nat) : VegaC00Primitive.bit m i = m.testBit i := by
  apply Bool.eq_iff_iff.mpr
  simp only [VegaC00Primitive.bit,Nat.beq_eq,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  exact Iff.rfl

/-- Encode exactly the first n Boolean decisions as a binary natural number. -/
def pack (flags : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => pack flags n ||| (if flags n then 2^n else 0)

theorem packed_bits (flags : Nat → Bool) (n i : Nat) :
    (pack flags n).testBit i = (decide (i<n) && flags i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,ih]
    by_cases eq : i=n
    · subst i
      cases h : flags n <;> simp [h,Nat.testBit_two_pow_self]
    · have ne : n≠i := Ne.symm eq
      have ix : i<n+1 ↔ i<n :=
        ⟨fun hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).resolve_right eq,
         Nat.lt_succ_of_lt⟩
      cases h : flags n <;> simp [h,Nat.testBit_two_pow,ne,ix]

theorem packed_bound (flags : Nat → Bool) (n : Nat) : pack flags n < 2^n := by
  apply Nat.lt_of_not_ge
  intro hn
  obtain ⟨j,hj,hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hn
  rw [packed_bits] at hbit
  simp [Nat.not_lt_of_ge hj] at hbit

def extendFlags (flags : Fin 13 → Bool) (i : Nat) :=
  if h : i<13 then flags ⟨i,h⟩ else false

theorem represents (flags : Fin 13 → Bool) :
    ∃ m : Fin 8192, ∀ i : Fin 13, VegaC00Primitive.bit m.val i.val = flags i := by
  refine ⟨⟨pack (extendFlags flags) 13,packed_bound _ 13⟩,?_⟩
  intro i
  rw [primitive_bit,packed_bits]
  simp [extendFlags,i.isLt]

theorem insert_bits (m i j : Nat) (high : 2^(i+1) ∣ m) :
    VegaC00Primitive.bit (m+2^i) j = (VegaC00Primitive.bit m j || decide (i=j)) := by
  obtain ⟨a,rfl⟩ := high
  have small : 2^i < 2^(i+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i)
  rw [primitive_bit, primitive_bit, Nat.two_pow_add_eq_or_of_lt small a,
    Nat.testBit_or,Nat.testBit_two_pow]

theorem lower_bit_clear (m i : Nat) (high : 2^(i+1) ∣ m) :
    VegaC00Primitive.bit m i = false := by
  obtain ⟨a,rfl⟩ := high
  rw [primitive_bit,Nat.testBit_two_pow_mul]
  simp [Nat.not_add_one_le_self i]

theorem keep_divisible (m i : Nat) (high : 2^(i+1) ∣ m) : 2^i ∣ m :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ i)) high

theorem insert_divisible (m i : Nat) (high : 2^(i+1) ∣ m) : 2^i ∣ m+2^i :=
  Nat.dvd_add (keep_divisible m i high) (Nat.dvd_refl _)

end VegaRayPolicies.MaskBits
#print axioms VegaRayPolicies.MaskBits.represents
#print axioms VegaRayPolicies.MaskBits.insert_bits
#print axioms VegaRayPolicies.MaskBits.lower_bit_clear
