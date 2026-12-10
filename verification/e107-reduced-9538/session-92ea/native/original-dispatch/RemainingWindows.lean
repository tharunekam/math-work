import AllShortCases

namespace OMA.E107Remaining
open E107ExactAccess

def verifiedIndices : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 28, 29, 50, 54, 61, 62, 75, 78, 80, 84, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 191, 192, 195, 196, 197, 198, 200, 204, 209, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 330, 331, 332, 333, 336, 337, 345, 346, 347, 348, 354, 444, 453, 465, 510, 513, 530, 534, 560, 563, 564, 570, 571, 572, 573, 576, 578, 585, 586, 587, 588, 594, 750, 751, 752, 753, 754, 756, 757, 758, 759, 762, 765, 766, 767, 768, 770, 774, 813, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 843, 855, 900, 901, 902, 903, 904, 906, 907, 908, 909, 910, 911, 912, 915, 916, 917, 918, 919, 920, 924, 963, 975]

theorem verified_dispatch : ∀ k ∈ verifiedIndices, e107DispatchCase k :=
  OMA.E107CompactProof.all_short_cases

def remainingAt (s n : Nat) : List Nat :=
  ((List.range n).map (fun j => s + j)).filter (fun k => !(verifiedIndices.contains k))

theorem range_iff_remaining (s n : Nat) :
    E107Window e107DispatchCase s n ↔
      ∀ k ∈ remainingAt s n, e107DispatchCase k := by
  constructor
  · intro h k hk
    have hm := (List.mem_filter.mp hk).1
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact h ⟨j, List.mem_range.mp hj⟩
  · intro h j
    by_cases hv : s + j.val ∈ verifiedIndices
    · exact verified_dispatch _ hv
    · apply h
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩, ?_⟩
      simp [hv]

#print axioms verified_dispatch
#print axioms range_iff_remaining

theorem window1_iff :
    E107Window e107DispatchCase 0 256 ↔
      ∀ k ∈ remainingAt 0 256, e107DispatchCase k :=
  range_iff_remaining 0 256

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem remaining1_count : (remainingAt 0 256).length = 207 := by
  decide +kernel

#print axioms window1_iff
#print axioms remaining1_count

theorem window2_iff :
    E107Window e107DispatchCase 256 256 ↔
      ∀ k ∈ remainingAt 256 256, e107DispatchCase k :=
  range_iff_remaining 256 256

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem remaining2_count : (remainingAt 256 256).length = 230 := by
  decide +kernel

#print axioms window2_iff
#print axioms remaining2_count

theorem window3_iff :
    E107Window e107DispatchCase 512 256 ↔
      ∀ k ∈ remainingAt 512 256, e107DispatchCase k :=
  range_iff_remaining 512 256

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem remaining3_count : (remainingAt 512 256).length = 226 := by
  decide +kernel

#print axioms window3_iff
#print axioms remaining3_count

theorem window4_iff :
    E107Window e107DispatchCase 768 222 ↔
      ∀ k ∈ remainingAt 768 222, e107DispatchCase k :=
  range_iff_remaining 768 222

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem remaining4_count : (remainingAt 768 222).length = 184 := by
  decide +kernel

#print axioms window4_iff
#print axioms remaining4_count

theorem finish_from_four_remainders
    (a : ∀ k ∈ remainingAt 0 256, e107DispatchCase k)
    (b : ∀ k ∈ remainingAt 256 256, e107DispatchCase k)
    (c : ∀ k ∈ remainingAt 512 256, e107DispatchCase k)
    (d : ∀ k ∈ remainingAt 768 222, e107DispatchCase k) :
    ∀ i : Fin 990, e107DispatchCase i.val := by
  have left : E107Window e107DispatchCase 0 512 :=
    e107WindowJoin (s := 0) (n := 256) (m := 256)
      (window1_iff.mpr a) (window2_iff.mpr b)
  have right : E107Window e107DispatchCase 512 478 :=
    e107WindowJoin (s := 512) (n := 256) (m := 222)
      (window3_iff.mpr c) (window4_iff.mpr d)
  have all : E107Window e107DispatchCase 0 990 :=
    e107WindowJoin (s := 0) (n := 512) (m := 478) left right
  intro i
  simpa only [Nat.zero_add] using all i

#print axioms finish_from_four_remainders

end OMA.E107Remaining
