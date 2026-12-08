import PositiveMaskSlices
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.MaximumCommonPrime.Positive

theorem mask_19_0 : slice 19 0=true := by decide +kernel
#print axioms mask_19_0

theorem mask_19_1 : slice 19 1=true := by decide +kernel
#print axioms mask_19_1

theorem mask_19_2 : slice 19 2=true := by decide +kernel
#print axioms mask_19_2

theorem mask_19_3 : slice 19 3=true := by decide +kernel
#print axioms mask_19_3

theorem mask_19_4 : slice 19 4=true := by decide +kernel
#print axioms mask_19_4

theorem mask_19_5 : slice 19 5=true := by decide +kernel
#print axioms mask_19_5

theorem positive_row_19 (j : Fin 46) : entryB 19 j.val = true := by
  apply from_slices _ j
  intro b
  obtain ⟨k,hk⟩ := b
  obtain rfl | rfl | rfl | rfl | rfl | rfl : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  · exact mask_19_0
  · exact mask_19_1
  · exact mask_19_2
  · exact mask_19_3
  · exact mask_19_4
  · exact mask_19_5
#print axioms positive_row_19
end A154258.MaximumCommonPrime.Positive
