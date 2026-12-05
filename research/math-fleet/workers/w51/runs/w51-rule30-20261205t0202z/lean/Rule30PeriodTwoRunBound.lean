import ForcedEastCone
import Rule30WestInverse
import Mathlib.Data.Nat.Bitwise

/-! A physical counterexample to the proposed uniform fourteen-zero bound
for even western rows in Theorem 15 of morpholib. An alternating center
drives a finite east with its only black initial site at +2. At even tick
148 the inverse decoder has fifteen consecutive western zeros. -/

namespace W51.PeriodTwoRunBound

open W51.ForcedEast W51.WestInverse

def wall (t : ℕ) : Bool := decide (t % 2 = 1)
def initial (j : ℕ) : Bool := (2 : ℕ).testBit j

theorem initial_singleton (j : ℕ) : initial j = decide (j = 1) := by
  change (2^1 : ℕ).testBit j = _
  rw [Nat.testBit_two_pow]
  simp only [eq_comm]

def neighbor (t : ℕ) := east wall initial t 1

private def packedEast : ℕ → ℕ
  | 0 => 2
  | t+1 =>
    let r := packedEast t
    Nat.bit (wall t) r ^^^ (r ||| (r >>> 1))

private theorem east_bit (t j : ℕ) : (packedEast t).testBit j = east wall initial t (j+1) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    change (Nat.bit (wall t) (packedEast t) ^^^ (packedEast t ||| (packedEast t >>> 1))).testBit j = _
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, east_succ,
      show 1+j = j+1 by omega, ih j, ih (j+1)]
    cases j with
    | zero => rw [Nat.testBit_bit_zero, east_zero]
    | succ j => rw [Nat.testBit_bit_succ, ih j]

private def pack (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, s => Nat.bit (f s) (pack f n (s+1))

private theorem pack_spec (f : ℕ → Bool) (n s j : ℕ) (bound : j < n) :
    (pack f n s).testBit j = f (s+j) := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rw [pack, Nat.testBit_bit_zero, Nat.add_zero]
    | succ j =>
      rw [pack, Nat.testBit_bit_succ, ih (s+1) j (by omega),
        show s+1+j = s+(j+1) by omega]

private def C : ℕ :=
  1326195297092764379081019328391522240267883068792927246507903938381758658700089001421482
private def E : ℕ :=
  346134240603738325019592995178460857355729843413861913921294751515185645962538961258674

set_option maxRecDepth 8192 in
private theorem c_code : pack wall 290 0 = C := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem e_code : pack (fun t => (packedEast t).testBit 0) 290 0 = E := by decide

private theorem c_bit (t : ℕ) (ht : t < 290) : C.testBit t = wall t := by
  rw [← c_code, pack_spec wall 290 0 t ht, Nat.zero_add]

private theorem e_bit (t : ℕ) (ht : t < 290) : E.testBit t = neighbor t := by
  rw [← e_code, pack_spec _ 290 0 t ht, Nat.zero_add]
  exact east_bit t 0

private def nextCol (a b : ℕ) := (b >>> 1) ^^^ (b ||| a)

private theorem next_bit (a b t : ℕ) : (nextCol a b).testBit t =
    xor (b.testBit (t+1)) (b.testBit t || a.testBit t) := by
  calc
    _ = (b.testBit (t+1) ^^ (b.testBit t || a.testBit t)) := by
      simp only [nextCol, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
        show 1+t = t+1 by omega]
    _ = _ := rfl

private def pair : ℕ → ℕ × ℕ
  | 0 => (C, nextCol E C)
  | d+1 =>
    let p := pair d
    (p.2, nextCol p.1 p.2)

private theorem sound (d : ℕ) :
    (∀ t, t+d < 290 → (pair d).1.testBit t = decode wall neighbor d t) ∧
    (∀ t, t+(d+1) < 290 → (pair d).2.testBit t = decode wall neighbor (d+1) t) := by
  induction d with
  | zero =>
    constructor
    · exact fun t ht => c_bit t (by omega)
    · intro t ht
      change (nextCol E C).testBit t = xor (wall (t+1)) (wall t || neighbor t)
      rw [next_bit, c_bit (t+1) (by omega), c_bit t (by omega), e_bit t (by omega)]
  | succ d ih =>
    constructor
    · exact ih.2
    · intro t ht
      change (nextCol (pair d).1 (pair d).2).testBit t = decode wall neighbor (d+2) t
      rw [next_bit, decode_two, ih.2 (t+1) (by omega), ih.2 t (by omega), ih.1 t (by omega)]

set_option maxRecDepth 8192 in
private theorem window_bits :
    (pair 123).1.testBit 148 = true ∧ (pair 139).1.testBit 148 = true ∧
    ∀ j : Fin 15, (pair (124+j.val)).1.testBit 148 = false := by decide

/-- The zero run in the actual driven decoder is flanked by two ones. -/
theorem fifteen_zeros :
    decode wall neighbor 123 148 = true ∧ decode wall neighbor 139 148 = true ∧
    ∀ j : Fin 15, decode wall neighbor (124+j.val) 148 = false := by
  refine ⟨((sound 123).1 148 (by omega)).symm.trans window_bits.1,
    ((sound 139).1 148 (by omega)).symm.trans window_bits.2.1, ?_⟩
  intro j
  exact ((sound (124+j.val)).1 148 (by have h := j.isLt; omega)).symm.trans (window_bits.2.2 j)

end W51.PeriodTwoRunBound
