import Archive45Coverage
import CatalogueOrder
import ExtensionCatalogue
import PackedWindow

namespace Erdos142Interval90.Near45
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.CatalogueCNF Erdos142Interval90.ExtensionClosure Erdos142Interval90.PackedWindow
open Erdos142Interval90.TruthColumns

private theorem translated_mask (s : Nat → Bool) (m i length : Nat) :
    mask (fun j => s (m+j)) i length = mask s (m+i) length := by
  induction length generalizing i with
  | zero => rfl
  | succ n ih => simp only [mask, ih, Nat.add_assoc]

set_option maxHeartbeats 2000000 in
theorem upper {m low high high24 target : Nat} {s : Nat → Bool} (free : Free s (m+45))
    (smallOK : initial m low = true) (all23 : CatalogueOrder.sorted.all (capped m high) = true)
    (one : capped m high24 31804531573431 = true) (two : capped m high24 32608170874599 = true)
    (boundLow : low+22 ≤ target) (bound23 : high+23 ≤ target) (bound24 : high24+24 ≤ target) :
    count s 0 (m+45) ≤ target := by
  let v := fun i => s (m+i)
  have tailFree : Free v 45 := free_translate free (Nat.le_refl (m+45))
  have size : count v 0 45 = count s m 45 := by simp only [v,count_translate,Nat.add_zero]
  have physical : mask v 0 45 = mask s m 45 := translated_mask s m 0 45
  have total : count s 0 (m+45) = count s 0 m + count s m 45 := count_append s 0 m 45
  have asMask : count v 0 45 = count (mask v 0 45).testBit 0 45 := by
    apply count_agree
    intro i _ hi
    simpa only [Nat.zero_add] using (mask_testBit v 0 45 i (by omega)).symm
  by_cases dense : 23 ≤ count v 0 45
  · obtain ⟨word,old,inc⟩ := Archive45.GeometricCoverage.covered tailFree dense
    have member := CatalogueOrder.listed old
    rcases ExtensionCatalogue.closed tailFree member inc with small | first | second
    · have ok := List.all_eq_true.mp CatalogueOrder.size_and_mask word member
      obtain ⟨pop,same⟩ := of_decide_eq_true
        (show decide (count word.testBit 0 45 = 23 ∧ mask word.testBit 0 45 = word) = true from ok)
      have equal := equal_mask_of_contains inc (by omega)
      rw [same] at equal
      have here := apply_cap free (physical.symm.trans equal) (List.all_eq_true.mp all23 word member)
      omega
    · have here := apply_cap free (physical.symm.trans first) one
      rw [first] at asMask
      have population : count (Nat.testBit 31804531573431) 0 45 = 24 := by decide +kernel
      omega
    · have here := apply_cap free (physical.symm.trans second) two
      rw [second] at asMask
      have population : count (Nat.testBit 32608170874599) 0 45 = 24 := by decide +kernel
      omega
  · have front : Free s m := fun a d hp room => free a d hp (by omega)
    have shortBound := initial_upper front smallOK
    omega

end Erdos142Interval90.Near45
