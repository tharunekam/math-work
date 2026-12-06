import Init.Data.Nat.Bitwise.Lemmas

/-!
# Truncate a natural-number sieve mask by intersection

This implements the same input truncation as the segmented prefix population count
used by @tushargupta-hy. The two operations give the same result at every width,
including width zero.
-/

namespace W844.LowBitChunk

/-- Retain the lowest `length` bits of a nonnegative sieve bitmap. -/
def clip (mask length : Nat) : Nat :=
  Nat.land mask (Nat.sub (Nat.pow 2 length) 1)

theorem clip_eq (mask length : Nat) : clip mask length = mask % 2 ^ length :=
  Nat.and_two_pow_sub_one_eq_mod mask length

/-- Use the donor's counting function and its zero-width convention. -/
def evaluate (count : Nat → Nat → Nat) (mask length : Nat) : Nat :=
  match Nat.beq length 0 with
  | false => count (clip mask length) length
  | true => 0

theorem evaluate_eq (count : Nat → Nat → Nat) (mask length : Nat) :
    evaluate count mask length = Bool.rec (count (Nat.mod mask (Nat.pow 2 length)) length) 0
      (Nat.beq length 0) := by
  unfold evaluate
  rw [clip_eq]
  cases Nat.beq length 0 <;> rfl

end W844.LowBitChunk

#print axioms W844.LowBitChunk.clip_eq
#print axioms W844.LowBitChunk.evaluate_eq
