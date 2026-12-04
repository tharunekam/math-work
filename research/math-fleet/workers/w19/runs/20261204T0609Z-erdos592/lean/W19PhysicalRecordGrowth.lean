/- SPDX-License-Identifier: Apache-2.0
Relate the linear growth in the full pair of recorded strings to the
actual number of cuts in any height-three trace realizing those strings.
-/
import W19StrictRecordGrowth
import W19RecordDigitLength
namespace W19PhysicalRecordGrowth
open W19StrictRecordGrowth W19FixedOrEscaping W19ActualTraceCover W19HigmanClock

theorem weight_bound {floor : ℕ} (t : Trace floor) :
    weight (record t.label)≤6*t.leftEvents.count .cut+2 := by
  obtain ⟨ll,lr⟩ := W19RecordDigitLength.trace_lengths t
  obtain ⟨sl,sr⟩ := W19RecordMass.trace_sums t
  have balance := W19ActualCutBalance.rootBalance t
  unfold weight mass
  omega

theorem cuts_grow (c : ℕ→Key) (start : ℕ) (different : ∀ n≥start,∀ i<n,c n≠c i)
    (mono : ∀ n≥start,∀ j≥n,keyLE (c n) (c j)) (k : ℕ) {floor : ℕ}
    (t : Trace floor) (atStep : record t.label=c (start+k)) :
    weight (c start)+k≤6*t.leftEvents.count .cut+2 := by
  exact (linear c start different mono k).trans (atStep ▸ weight_bound t)
end W19PhysicalRecordGrowth
