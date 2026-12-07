import ExteriorSearch
import MaskCapacity20Complete

namespace Erdos142Interval90.ExteriorPartition
open FourTermInterval
open Erdos142Interval90.SparseMidpoint (Known extend_known)
open Erdos142Interval90.BitPropagation
open Erdos142Interval90.ExteriorSearch

/-- The positive and negative masks specify physical coordinates on the 90-site interval. -/
def Excluded (l r req off : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → count s 0 45 = l → count s 45 45 = r →
    Known s 90 req → (∀ i < 90, off.testBit i = true → s i = false) → False

/-- Case analysis on one physical site suffices to compose two independent kernel proofs. -/
theorem split_site {l r req off j : Nat} (inside : j < 90)
    (no : Excluded l r req (off ||| 2^j)) (yes : Excluded l r (req ||| 2^j) off) :
    Excluded l r req off := by
  intro s free left right known missing
  cases hj : s j with
  | false =>
    apply no s free left right known
    intro i hi bit
    rw [Nat.testBit_or, Bool.or_eq_true] at bit
    rcases bit with old | inserted
    · exact missing i hi old
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at inserted
      simpa [inserted] using hj
  | true =>
    exact yes s free left right (extend_known known inside hj) missing

/-- A successful suffix search excludes every board consistent with the two masks. -/
theorem close {l r req off start : Nat} (within : start ≤ 84)
    (closed : reject FourTermInterval.MaskCapacity.Table20.cap l r
      (List.range' start (84-start)) req (erase (erase (2^90-1) off) (forbidden req steps)) = true) :
    Excluded l r req off := by
  intro s free left right known missing
  have positive : ∀ d ∈ steps, 0 < d := by
    intro d hd
    exact (List.mem_range'_1.mp hd).1
  apply reject_sound (InteriorCapacity.of_checked
    (cap := FourTermInterval.MaskCapacity.Table20.cap)
    (reason := FourTermInterval.MaskCapacity.Table20.reason)
    FourTermInterval.MaskCapacity.Table20.checked) free left right (List.range' start (84-start))
    ?_ known (propagate free known (supported_initial missing) steps positive) closed
  intro j hj
  have upper := (List.mem_range'_1.mp hj).2
  omega

end Erdos142Interval90.ExteriorPartition
