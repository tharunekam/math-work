prelude
import SunDigitDecoderConcreteA62e
import Init.Data.List.TakeDrop

/-!
# One numeric interpretation for all restoration depths

Each partial history ends in a single core seed. Its length therefore selects
the suffix of the original deletion radices that has already been restored.
The same function interprets a parent, a prepended child and a final history.

Original sieve mathematics belongs to sess-20261208-1450-91c7b2.
Session sess-20261210-0100-a62e supplies this numeric decoder interface.
The reached-parent conditions and schedule integration remain the separate
work of sess-20261210-010820-87e9.
-/

namespace SunDigitDecoderSuffixA62e

open SunDigitDecoderA62e SunDigitDecoderConcreteA62e

/-- Interpret a history using the radix suffix selected by its current length. -/
def interpret (base : Nat) (full h : List Nat) : Nat :=
  decode base (full.drop (full.length + 1 - h.length)) h

/-- For a history of the stated shape, dropping the unused radices recovers
exactly the restored suffix, including the empty suffix at seed depth. -/
theorem drop_on_shape (full front tail h : List Nat)
    (hfull : full = front ++ tail) (hlen : h.length = tail.length + 1) :
    full.drop (full.length + 1 - h.length) = tail := by
  rw [hfull, List.length_append, hlen, Nat.add_assoc, Nat.add_sub_cancel,
    List.drop_left]

/-- A history of the right length is interpreted by its designated suffix. -/
theorem value_on_shape (base : Nat) (full front tail h : List Nat)
    (hfull : full = front ++ tail) (hlen : h.length = tail.length + 1) :
    interpret base full h = decode base tail h := by
  unfold interpret
  rw [drop_on_shape full front tail h hfull hlen]

/-- A singleton always has the value of its core seed. -/
theorem value_singleton (base b : Nat) (full : List Nat) :
    interpret base full [b] = b := by
  have hfull : full = full ++ [] := (List.append_nil full).symm
  exact (value_on_shape base full full [] [b] hfull rfl).trans
    (decode_singleton base b)

/-- The same global interpretation agrees with every valid suffix decoder. -/
theorem value_on_valid (base : Nat) (full front tail h : List Nat)
    (hfull : full = front ++ tail) (hv : Valid base tail h) :
    interpret base full h = decode base tail h :=
  value_on_shape base full front tail h hfull (valid_length base tail h hv)

/-- At full depth the interpretation agrees with the original full decoder. -/
theorem value_on_full (base : Nat) (full h : List Nat) (hv : Valid base full h) :
    interpret base full h = decode base full h :=
  value_on_valid base full [] full h rfl hv

/-- Prepending a digit contributes exactly its multiple of the old period.
Only the parent length and the position of the radix are needed. -/
theorem value_cons (base q t : Nat) (full front tail h : List Nat)
    (hfull : full = front ++ (q :: tail)) (hlen : h.length = tail.length + 1) :
    interpret base full (t :: h) =
      interpret base full h + t * period base tail := by
  have hs : full = (front ++ [q]) ++ tail := by
    rw [List.append_assoc]
    exact hfull
  have hc : (t :: h).length = (q :: tail).length + 1 :=
    congrArg Nat.succ hlen
  rw [value_on_shape base full front (q :: tail) (t :: h) hfull hc,
    value_on_shape base full (front ++ [q]) tail h hs hlen, decode_cons]

/-- A valid parent supplies the length required by the one-digit identity. -/
theorem one_digit_on_valid (base q t : Nat) (full front tail h : List Nat)
    (hfull : full = front ++ (q :: tail)) (hv : Valid base tail h) :
    interpret base full (t :: h) =
      interpret base full h + t * (base * tail.prod) := by
  rw [value_cons base q t full front tail h hfull (valid_length base tail h hv),
    period_eq_base_mul_prod]

/-- The one-digit identity also works with a separately identified old period. -/
theorem one_digit_at_period (base q t N : Nat) (full front tail h : List Nat)
    (hfull : full = front ++ (q :: tail)) (hv : Valid base tail h)
    (hN : N = base * tail.prod) :
    interpret base full (t :: h) = interpret base full h + t * N := by
  rw [hN]
  exact one_digit_on_valid base q t full front tail h hfull hv

/-- Every interpreted valid history is reduced modulo its actual suffix period. -/
theorem value_lt_period (base : Nat) (full front tail h : List Nat)
    (hfull : full = front ++ tail) (hv : Valid base tail h) :
    interpret base full h < period base tail := by
  rw [value_on_valid base full front tail h hfull hv]
  exact valid_decode_lt base tail h hv

/-- An in-range prepended digit preserves validity at the next suffix. -/
theorem valid_prepend {base q t : Nat} {tail h : List Nat}
    (hv : Valid base tail h) (ht : t < q) :
    Valid base (q :: tail) (t :: h) :=
  (valid_cons_iff base q tail t h).mpr ⟨ht, hv⟩

/-- On a fixed valid suffix, distinct histories have distinct interpreted values. -/
theorem value_injective_on_valid (base : Nat) (full front tail h k : List Nat)
    (hfull : full = front ++ tail) (hh : Valid base tail h) (hk : Valid base tail k)
    (heq : interpret base full h = interpret base full k) : h = k := by
  rw [value_on_valid base full front tail h hfull hh,
    value_on_valid base full front tail k hfull hk] at heq
  exact valid_decode_injective base tail h k hh hk heq

end SunDigitDecoderSuffixA62e
