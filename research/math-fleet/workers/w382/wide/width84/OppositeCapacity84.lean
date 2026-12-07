import Extrema
import Parity
import Sparse33Logic
import MaskCapacity

namespace Erdos142Interval90.Width84Opposite

open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.SparseMidpoint (Known clean clean_of_known extend_known)

/-- The locally checkable assertion provided by the 21-site capacity table. -/
def Capacity (cap : Nat → Nat) : Prop :=
  ∀ w, w < 2^21 → ∀ t : Nat → Bool, Free t 21 →
    (∀ j < 21, t j = true → w.testBit j = true) → count t 0 21 ≤ cap w

theorem capacity_of_checked {cap reason : Nat → Nat}
    (checked : ∀ w, w < 2^21 → MaskCapacity.valid 21 cap reason w = true) : Capacity cap :=
  fun w range t free support => MaskCapacity.sound checked w range t free support

/-- Keep a physical point only when adding it to the required mask preserves freeness. -/
def available (board required : Nat) (place : Nat → Nat) : Nat :=
  mask (fun i => clean board (required ||| 2^(place i))) 0 21

private theorem mask_bound (s : Nat → Bool) (a n : Nat) : mask s a n < 2^n := by
  induction n generalizing a with
  | zero => decide
  | succ n ih =>
    have h := ih (a+1)
    rw [mask, Nat.pow_succ]
    split <;> omega

theorem block {s : Nat → Bool} {board required : Nat} {cap : Nat → Nat}
    (cert : Capacity cap) (free : Free s board) (known : Known s board required)
    (place : Nat → Nat) (fits : ∀ j < 21, place j < board)
    (localFree : Free (fun i => s (place i)) 21) :
    count (fun i => s (place i)) 0 21 ≤ cap (available board required place) := by
  apply cert _ (mask_bound _ 0 21) _ localFree
  intro j hj on
  unfold available
  rw [mask_testBit _ 0 21 j hj, Nat.zero_add]
  exact clean_of_known free (extend_known known (fits j hj) on)

private theorem split_count (s : Nat → Bool) (a m n : Nat) :
    count s a (m+n) = count s a m + count s (a+m) n := by
  induction m generalizing a with
  | zero => simp [count]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [count]
    rw [ih (a+1), show a+1+m=a+(m+1) by omega]
    omega

def contiguous (cap : Nat → Nat) (w : Nat) : Nat :=
  cap (available 84 w (fun i => 42+i)) + cap (available 84 w (fun i => 63+i))

def parity (cap : Nat → Nat) (w : Nat) : Nat :=
  cap (available 84 w (fun i => 42+(2*i+0))) + cap (available 84 w (fun i => 42+(2*i+1)))

/-- Every admissible extension is bounded in two orders on the same 42 physical coordinates. -/
theorem opposite_upper {s : Nat → Bool} {w : Nat} {cap : Nat → Nat}
    (cert : Capacity cap) (free : Free s 84) (known : Known s 84 w) :
    count s 42 42 ≤ min (contiguous cap w) (parity cap w) := by
  have a := block cert free known (fun i => 42+i) (by intro j hj; omega)
    (free_translate (start := 42) free (by decide))
  have b := block cert free known (fun i => 63+i) (by intro j hj; omega)
    (free_translate (start := 63) free (by decide))
  have translated := free_translate (start := 42) (width := 42) free (by decide)
  have even := block cert free known (fun i => 42+(2*i+0)) (by intro j hj; omega)
    (part_free (n := 21) (b := 0) translated (by decide))
  have odd := block cert free known (fun i => 42+(2*i+1)) (by intro j hj; omega)
    (part_free (n := 21) (b := 1) translated (by decide))
  have direct := split_count s 42 21 21
  have stepped := Erdos142Interval90.count_split (fun i => s (42+i)) 0 21
  change count (fun i => s (42+i)) 0 42 =
    count (fun i => s (42+(2*i+0))) 0 21 + count (fun i => s (42+(2*i+1))) 0 21 at stepped
  simp only [count_translate, Nat.add_zero] at a b stepped
  change count s 42 42 = count s 42 21 + count s 63 21 at direct
  apply Nat.le_min.mpr
  exact ⟨by unfold contiguous; omega, by unfold parity; omega⟩

end Erdos142Interval90.Width84Opposite
