import PhysicalContacts
import Boards23

namespace Erdos142Interval90.FortyWitnesses

open FourTermInterval.Extrema
open Erdos142Interval90.DenseRightSpectrum.PhysicalContacts

private theorem count_eq_physical (s : Nat → Bool) (i n : Nat) :
    count s i n = FourTermInterval.count s i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [count, FourTermInterval.count, ih]

/-- Combine the physical half-masks in the same bit order as the board archive. -/
private theorem listed_words :
    boards.all (fun p => boards23.contains (p.1 + 2^45 * p.2)) = true := by decide +kernel

theorem covers_23_17 {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (right : count s 45 45 = 17) :
    ∃ w ∈ boards23, ∀ i, i < 90 → s i = w.testBit i := by
  have wholeFree : FourTermInterval.Free s 90 := free
  have hleft : FourTermInterval.count s 0 45 = 23 := (count_eq_physical s 0 45).symm.trans left
  have hright : FourTermInterval.count s 45 45 = 17 := (count_eq_physical s 45 45).symm.trans right
  have pair := (physical_contacts_iff (mask s 0 45) (mask s 45 45)).mpr
    ⟨s, wholeFree, hleft, hright, rfl, rfl⟩
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp listed_words _ pair)
  have append : mask s 0 90 = mask s 0 45 + 2^45 * mask s 45 45 :=
    FourTermInterval.PrefixCatalogue.mask_append s 0 45 45
  refine ⟨mask s 0 90, ?_, ?_⟩
  · rw [append]
    exact listed
  · intro i hi
    simpa only [Nat.zero_add] using (mask_testBit s 0 90 i hi).symm

#print axioms covers_23_17
end Erdos142Interval90.FortyWitnesses
