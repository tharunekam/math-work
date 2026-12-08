import PageWindow

namespace PageWindow

/-- Physical input layout from Packet.byte and Packet.bit in the original source. -/
def originalBit (old : Nat → Nat) (offset : Nat) : Nat :=
  let byteOffset := offset / 8
  let byte := (old (byteOffset / 512) >>> (8 * (byteOffset % 512))) % 2^8
  (byte >>> (7 - offset % 8)) % 2

private theorem mod_two_as_bit (x : Nat) : x % 2 = (if x.testBit 0 then 1 else 0) := by
  by_cases one : x % 2 = 1
  · have bit := Nat.mod_two_eq_one_iff_testBit_zero.mp one
    simp [bit, one]
  · cases bit : x.testBit 0 with
    | false => simp; omega
    | true => exact False.elim (one (Nat.mod_two_eq_one_iff_testBit_zero.mpr bit))

/-- The precisely necessary byte-reversal binding between the two page archives. -/
theorem originalBit_eq (old new : Nat → Nat)
    (reverse_bytes : ∀ q r, r < 4096 →
      (new q).testBit (4095-r) = (old q).testBit (8*(r/8) + (7-r%8)))
    (offset : Nat) :
    originalBit old offset = (if streamBit new offset then 1 else 0) := by
  have q : offset / 8 / 512 = offset / 4096 := by omega
  have r : offset / 8 % 512 = offset % 4096 / 8 := by omega
  have bit : offset % 8 = offset % 4096 % 8 := by omega
  have small : 7 - offset % 8 < 8 := by omega
  have aligned := reverse_bytes (offset / 4096) (offset % 4096) (by omega)
  simp only [originalBit, mod_two_as_bit, Nat.testBit_shiftRight, Nat.add_zero,
    Nat.testBit_mod_two_pow, decide_eq_true small, Bool.true_and, streamBit]
  rw [q, r, bit]
  exact congrArg (fun b : Bool => if b then (1 : Nat) else 0) aligned.symm

end PageWindow

#print axioms PageWindow.originalBit_eq
