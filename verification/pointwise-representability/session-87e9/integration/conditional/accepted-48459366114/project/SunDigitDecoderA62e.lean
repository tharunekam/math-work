prelude
import Init.Data.List.Pairwise
import Init.Data.List.Nat.Prod
import Init.Data.List.Lemmas
import Init.Data.Nat.Basic
import Init.RCases

/-!
# Numeric decoding of valid restoration histories

A history ends with the singleton core seed. Restoring a digit prepends it,
so the completed digit order is the original deletion-radix order. The
numeric suffix has period `base * qs.prod`. The two one-step arithmetic
premises below have exactly the signatures of `bounded_lift` and
`lift_eq_iff` in SunDigitArithmeticA62e. Keeping them explicit makes this
generic decoder independent of the arithmetic and schedule modules.

Original sieve mathematics: sess-20261208-1450-91c7b2. Numeric decoder:
sess-20261210-0100-a62e. The separate iteration and reached-history
invariants belong to session 87e9's integration work.
-/

namespace SunDigitDecoderA62e

/-- A reduced base plus an in-range digit stays below the enlarged period. -/
abbrev LiftBound : Prop :=
  ∀ {N q b t : Nat}, b < N → t < q → b + t * N < q * N

/-- Equality of two lifts of reduced bases determines the base and the digit. -/
abbrev LiftEq : Prop :=
  ∀ {N b c t u : Nat}, 0 < N → b < N → c < N →
    (b + t * N = c + u * N ↔ b = c ∧ t = u)

/-- Period of the seed extended by the given original-order radices. -/
def period (base : Nat) : List Nat → Nat
  | [] => base
  | q :: qs => q * period base qs

/-- A valid history has one in-range digit per radix, then one reduced seed. -/
def Valid (base : Nat) : List Nat → List Nat → Prop
  | [], h => ∃ b : Nat, b < base ∧ h = [b]
  | _ :: _, [] => False
  | q :: qs, t :: h => t < q ∧ Valid base qs h

/-- Decode a history from its seed outward. Malformed shapes return zero
at the malformed suffix; all correctness statements require validity. -/
def decode (base : Nat) : List Nat → List Nat → Nat
  | [], [b] => b
  | _ :: qs, t :: h => decode base qs h + t * period base qs
  | _, _ => 0

/-- The recursive period is the base period times the radix product. -/
theorem period_eq_base_mul_prod (base : Nat) (qs : List Nat) :
    period base qs = base * qs.prod := by
  induction qs with
  | nil => exact (Nat.mul_one base).symm
  | cons q qs ih =>
    change q * period base qs = base * (q * qs.prod)
    rw [ih]
    exact Nat.mul_left_comm q base qs.prod

/-- At depth zero there is exactly one reduced seed and no extra suffix. -/
theorem valid_nil_iff (base : Nat) (h : List Nat) :
    Valid base [] h ↔ ∃ b : Nat, b < base ∧ h = [b] :=
  Iff.rfl

/-- Every reduced seed forms a valid initial history. -/
theorem valid_singleton {base b : Nat} (hb : b < base) :
    Valid base [] [b] :=
  ⟨b, hb, rfl⟩

/-- A prepended digit is valid precisely when it is in range and its tail is valid. -/
theorem valid_cons_iff (base q : Nat) (qs : List Nat) (t : Nat) (h : List Nat) :
    Valid base (q :: qs) (t :: h) ↔ t < q ∧ Valid base qs h :=
  Iff.rfl

/-- The singleton seed decodes to its own natural value. -/
theorem decode_singleton (base b : Nat) : decode base [] [b] = b :=
  rfl

/-- A prepended digit contributes its multiple of the suffix period. -/
theorem decode_cons (base q : Nat) (qs : List Nat) (t : Nat) (h : List Nat) :
    decode base (q :: qs) (t :: h) = decode base qs h + t * period base qs :=
  rfl

/-- Product form of the lifted-value equation used by numeric restoration. -/
theorem decode_cons_prod (base q : Nat) (qs : List Nat) (t : Nat) (h : List Nat) :
    decode base (q :: qs) (t :: h) = decode base qs h + t * (base * qs.prod) := by
  rw [decode_cons, period_eq_base_mul_prod]

/-- The number of digits is the number of radices, with one additional seed entry. -/
theorem valid_length (base : Nat) (qs h : List Nat) (hv : Valid base qs h) :
    h.length = qs.length + 1 := by
  induction qs generalizing h with
  | nil =>
    obtain ⟨b, _, rfl⟩ := (valid_nil_iff base h).mp hv
    rfl
  | cons q qs ih =>
    cases h with
    | nil => exact False.elim hv
    | cons t h =>
      have ht := (valid_cons_iff base q qs t h).mp hv
      exact congrArg Nat.succ (ih h ht.2)

/-- Decoding any valid history gives a reduced natural representative. -/
theorem decode_lt (lift_bound : LiftBound) (base : Nat) (qs h : List Nat)
    (hv : Valid base qs h) : decode base qs h < period base qs := by
  induction qs generalizing h with
  | nil =>
    obtain ⟨b, hb, rfl⟩ := (valid_nil_iff base h).mp hv
    exact hb
  | cons q qs ih =>
    cases h with
    | nil => exact False.elim hv
    | cons t h =>
      have ht := (valid_cons_iff base q qs t h).mp hv
      exact lift_bound (ih h ht.2) ht.1

/-- Numeric equality is injective on valid histories for the same radix list. -/
theorem decode_injective (lift_bound : LiftBound) (lift_eq : LiftEq)
    (base : Nat) (qs h k : List Nat) (hh : Valid base qs h) (hk : Valid base qs k)
    (heq : decode base qs h = decode base qs k) : h = k := by
  induction qs generalizing h k with
  | nil =>
    obtain ⟨b, _, rfl⟩ := (valid_nil_iff base h).mp hh
    obtain ⟨c, _, rfl⟩ := (valid_nil_iff base k).mp hk
    have hbc : b = c := heq
    subst c
    rfl
  | cons q qs ih =>
    cases h with
    | nil => exact False.elim hh
    | cons t h =>
      cases k with
      | nil => exact False.elim hk
      | cons u k =>
        have vh := (valid_cons_iff base q qs t h).mp hh
        have vk := (valid_cons_iff base q qs u k).mp hk
        have bh := decode_lt lift_bound base qs h vh.2
        have bk := decode_lt lift_bound base qs k vk.2
        have hp : 0 < period base qs := Nat.zero_lt_of_lt bh
        have parts := (@lift_eq (period base qs) (decode base qs h)
          (decode base qs k) t u hp bh bk).mp heq
        have htu : t = u := parts.2
        have htail : h = k := ih h k vh.2 vk.2 parts.1
        subst u
        subst k
        rfl

/-- Distinct valid histories decode to a list of distinct natural representatives. -/
theorem map_decode_nodup (lift_bound : LiftBound) (lift_eq : LiftEq)
    (base : Nat) (qs : List Nat) (histories : List (List Nat))
    (hn : histories.Nodup) (hv : ∀ h ∈ histories, Valid base qs h) :
    (histories.map (decode base qs)).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hn)
  intro h k hh hk hne heq
  exact hne (decode_injective lift_bound lift_eq base qs h k (hv h hh) (hv k hk) heq)

/-- Numeric projection preserves the list length and distinctness, and each value
lies below the full mixed-radix period. -/
theorem decoded_list_spec (lift_bound : LiftBound) (lift_eq : LiftEq)
    (base : Nat) (qs : List Nat) (histories : List (List Nat))
    (hn : histories.Nodup) (hv : ∀ h ∈ histories, Valid base qs h) :
    (histories.map (decode base qs)).length = histories.length ∧
    (histories.map (decode base qs)).Nodup ∧
    ∀ n ∈ histories.map (decode base qs), n < base * qs.prod := by
  refine ⟨List.length_map (decode base qs),
    map_decode_nodup lift_bound lift_eq base qs histories hn hv, ?_⟩
  intro n hn'
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hn'
  rw [← period_eq_base_mul_prod]
  exact decode_lt lift_bound base qs h (hv h hh)

end SunDigitDecoderA62e
