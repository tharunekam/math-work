prelude
import SunDigitDecoderA62e
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Mod
import Init.Data.Nat.Lemmas

/-!
# Unconditional mixed-radix decoding and recovery

The generic decoder already has a source-bound native receipt. Here direct
quotient and remainder recovery discharge its two arithmetic premises without
any assumption about a schedule, primality or the existence of a survivor.
The original prime-order peeling argument belongs to sess-20261208-1450-91c7b2.
Numeric realization is in the scope of sess-20261210-0100-a62e.
-/

namespace SunDigitDecoderConcreteA62e

open SunDigitDecoderA62e

/-- The old representative is the remainder of a legal lift. -/
theorem lift_remainder {N b : Nat} (t : Nat) (hb : b < N) :
    (b + t * N) % N = b := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- The new digit is the quotient of a legal lift. -/
theorem lift_quotient {N b : Nat} (t : Nat) (hb : b < N) :
    (b + t * N) / N = t := by
  rw [Nat.add_mul_div_right b t (Nat.zero_lt_of_lt hb),
    Nat.div_eq_of_lt hb, Nat.zero_add]

/-- Every reduced base and in-range digit lift into the product period. -/
theorem lift_bound : LiftBound := by
  intro N q b t hb ht
  have h : b + t * N < (Nat.succ t) * N := by
    rw [Nat.succ_mul, Nat.add_comm (t * N) N]
    exact Nat.add_lt_add_right hb _
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right N (Nat.succ_le_of_lt ht))

/-- Equality of lifts is exactly equality of both recovered components. -/
theorem lift_eq : LiftEq := by
  intro N b c t u _ hb hc
  constructor
  · intro h
    have hrem := congrArg (fun z : Nat => z % N) h
    have hquot := congrArg (fun z : Nat => z / N) h
    change (b + t * N) % N = (c + u * N) % N at hrem
    change (b + t * N) / N = (c + u * N) / N at hquot
    rw [lift_remainder t hb, lift_remainder u hc] at hrem
    rw [lift_quotient t hb, lift_quotient u hc] at hquot
    exact ⟨hrem, hquot⟩
  · intro h
    rw [h.1, h.2]

/-- Every valid history decodes below its exact suffix period. -/
theorem valid_decode_lt (base : Nat) (qs h : List Nat) (hv : Valid base qs h) :
    decode base qs h < period base qs :=
  decode_lt lift_bound base qs h hv

/-- A valid history is determined by its decoded value and its radix list. -/
theorem valid_decode_injective (base : Nat) (qs h k : List Nat)
    (hh : Valid base qs h) (hk : Valid base qs k)
    (heq : decode base qs h = decode base qs k) : h = k :=
  decode_injective lift_bound lift_eq base qs h k hh hk heq

/-- A recovered digit and its suffix value are the quotient and remainder
of the full decoded value at the suffix period. -/
theorem recover_digit_and_tail (base q t : Nat) (qs h : List Nat)
    (hh : Valid base qs h) :
    decode base (q :: qs) (t :: h) / period base qs = t ∧
    decode base (q :: qs) (t :: h) % period base qs = decode base qs h := by
  rw [decode_cons]
  have hb := valid_decode_lt base qs h hh
  exact ⟨lift_quotient t hb, lift_remainder t hb⟩

/-- Mapping a duplicate-free list of valid histories preserves its length
and distinctness and yields only reduced numerical representatives. -/
theorem numeric_list_spec (base : Nat) (qs : List Nat) (histories : List (List Nat))
    (hn : histories.Nodup) (hv : ∀ h ∈ histories, Valid base qs h) :
    (histories.map (decode base qs)).length = histories.length ∧
    (histories.map (decode base qs)).Nodup ∧
    ∀ n ∈ histories.map (decode base qs), n < base * qs.prod :=
  decoded_list_spec lift_bound lift_eq base qs histories hn hv

end SunDigitDecoderConcreteA62e
