import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ManyRootsField
import FleetResearch.W23.A401119.ManyRootsWord
import Mathlib

namespace MathFleet.W23.A401119

section

variable {R : Type*} [CommRing R]

theorem packed_value_congr (z : R) (w a b : ℕ)
    (h : ∀ i < w, a.testBit i = b.testBit i) : packedValue z w a = packedValue z w b := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2) =
      (if b.testBit 0 then 1 else 0) + z * packedValue z w (b/2)
    rw [h 0 (Nat.zero_lt_succ w), ih (a/2) (b/2) (fun i hi => by
      rw [Nat.testBit_div_two, Nat.testBit_div_two]
      exact h (i+1) (by omega))]

theorem packed_value_mod (z : R) (w a : ℕ) :
    packedValue z w (a % 2 ^ w) = packedValue z w a := by
  apply packed_value_congr
  intro i hi
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

theorem packed_value_xor (z : R) (h2 : (1:R)+1=0) (w a b : ℕ) :
    packedValue z w (a ^^^ b) = packedValue z w a + packedValue z w b := by
  induction w generalizing a b with
  | zero => simp [packedValue]
  | succ w ih =>
    have hbit (x y : Bool) : (if x ^^ y then (1:R) else 0) =
        (if x then 1 else 0) + (if y then 1 else 0) := by
      cases x <;> cases y <;> simp_all
    simp only [packedValue, Nat.testBit_xor, Nat.xor_div_two, ih, hbit, mul_add]
    ring

theorem packed_value_zero (z : R) (w : ℕ) : packedValue z w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [packedValue, ih]

theorem packed_value_X (z : R) (h2 : (1:R)+1=0) (w red a : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedX w red a) = z * packedValue z w a := by
  have hs : packedValue z (w+1) (a*2) = z * packedValue z w a := by
    simp [packedValue, Nat.testBit_zero]
  rw [packedX, packed_value_mod, packed_value_xor z h2, ← hs, packed_value_high]
  cases (a*2).testBit w <;> simp [hz, packed_value_zero]

theorem packed_mul_aux_sound (z : R) (h2 : (1:R)+1=0) (w red a k b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMulAux w red a k b) = packedValue z w a * packedValue z k b := by
  induction k generalizing b with
  | zero => simp [packedMulAux, packedValue, packed_value_zero]
  | succ k ih =>
    rw [packedMulAux, packed_value_xor z h2, packed_value_X z h2 w red _ hz, ih]
    change packedValue z w (if b.testBit 0 then a else 0) +
      z * (packedValue z w a * packedValue z k (b/2)) =
      packedValue z w a * ((if b.testBit 0 then 1 else 0) + z * packedValue z k (b/2))
    cases b.testBit 0 <;> simp [packed_value_zero] <;> ring

theorem packed_mul_sound (z : R) (h2 : (1:R)+1=0) (w red a b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMul w red a b) = packedValue z w a * packedValue z w b := by
  rw [packedMul, packed_value_mod, packed_mul_aux_sound z h2 w red a w b hz]

theorem packed_value_one (z : R) {w : ℕ} (hw : 0 < w) : packedValue z w 1 = 1 := by
  cases w with
  | zero => omega
  | succ w => simp [packedValue, packed_value_zero]

end

end MathFleet.W23.A401119
