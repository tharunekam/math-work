import Combined44
import Sharp68Split
import Sharp68R23Complete
import Sharp68R24Complete

namespace Erdos142Interval90.Sharp68
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.CatalogueCNF Erdos142Interval90.ExtensionClosure
open Erdos142Interval90.FringeCover.Width68

set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem same23 : high23.map (fun r => r.input.word) = CatalogueOrder.sorted := by decide +kernel
private theorem first24 : 31804531573431 ∈ high24.map (fun r => r.input.word) := by decide +kernel
private theorem second24 : 32608170874599 ∈ high24.map (fun r => r.input.word) := by decide +kernel

private theorem counted_mask (v : Nat → Bool) : count v 0 45 = count (mask v 0 45).testBit 0 45 := by
  apply count_agree
  intro j _ inside
  simpa only [Nat.zero_add] using (mask_testBit v 0 45 j (by omega)).symm

/-- The archived list covers every actual 45-site selection of population
at least 23. Its complete extension family identifies the two 24-point cases. -/
theorem largeEnd {s : Nat → Bool} (free : Free s 90) (large : 23 ≤ count s 23 45) :
    count s 0 68 ≤ 33 := by
  let v := fun i => s (23+i)
  have legal : Free v 45 := free_translate free (by decide : 23+45 ≤ 90)
  have size : count v 0 45 = count s 23 45 := by simp only [v,count_translate,Nat.add_zero]
  have physical : mask v 0 45 = mask s 23 45 := by simp only [v,shift_mask,Nat.add_zero]
  have dense : 23 ≤ count v 0 45 := by omega
  obtain ⟨m,old,contains⟩ := Archive45.GeometricCoverage.covered legal dense
  have member := CatalogueOrder.listed old
  have whole : count s 0 68 = count s 0 23 + count s 23 45 := count_append s 0 23 45
  rcases ExtensionCatalogue.closed legal member contains with small | first | second
  · have checked := List.all_eq_true.mp CatalogueOrder.size_and_mask m member
    obtain ⟨pop,equal⟩ := of_decide_eq_true (show decide (count m.testBit 0 45 = 23 ∧ mask m.testBit 0 45 = m) = true from checked)
    have same := equal_mask_of_contains contains (by omega)
    rw [equal] at same
    have mem : mask s 23 45 ∈ high23.map (fun r => r.input.word) := by
      rw [same23,←physical,same]
      exact member
    have low := high23Bound free mem
    omega
  · have mem : mask s 23 45 ∈ high24.map (fun r => r.input.word) := by
      rw [←physical, first]
      exact first24
    have pop := counted_mask v
    rw [first] at pop
    have value : count (Nat.testBit 31804531573431) 0 45 = 24 := by decide +kernel
    have low := high24Bound free mem
    omega
  · have mem : mask s 23 45 ∈ high24.map (fun r => r.input.word) := by
      rw [←physical, second]
      exact second24
    have pop := counted_mask v
    rw [second] at pop
    have value : count (Nat.testBit 32608170874599) 0 45 = 24 := by decide +kernel
    have low := high24Bound free mem
    omega

end Erdos142Interval90.Sharp68
