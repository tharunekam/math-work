import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard12 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_4834065601_2 : scan19 4834065601 2 = true := by decide +kernel
private theorem ok_4834065601_7 : scan19 4834065601 7 = true := by decide +kernel
private theorem ok_4834065601_9 : scan19 4834065601 9 = true := by decide +kernel
private theorem ok_4834065601_12 : scan19 4834065601 12 = true := by decide +kernel
private theorem ok_4834065601_16 : scan19 4834065601 16 = true := by decide +kernel
private theorem ok_4834065601_17 : scan19 4834065601 17 = true := by decide +kernel
private theorem ok_4834065601_18 : scan19 4834065601 18 = true := by decide +kernel
private theorem ok_4834065601 : scan restMasks prefixMod 4834065601 = true := by
  apply scan_of_t19 4834065601
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4834065601_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4834065601_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4834065601_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4834065601_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4834065601_16
  · exact ok_4834065601_17
  · exact ok_4834065601_18
private theorem ok_4841862481_0 : scan19 4841862481 0 = true := by decide +kernel
private theorem ok_4841862481_3 : scan19 4841862481 3 = true := by decide +kernel
private theorem ok_4841862481_8 : scan19 4841862481 8 = true := by decide +kernel
private theorem ok_4841862481_10 : scan19 4841862481 10 = true := by decide +kernel
private theorem ok_4841862481_13 : scan19 4841862481 13 = true := by decide +kernel
private theorem ok_4841862481_17 : scan19 4841862481 17 = true := by decide +kernel
private theorem ok_4841862481_18 : scan19 4841862481 18 = true := by decide +kernel
private theorem ok_4841862481 : scan restMasks prefixMod 4841862481 = true := by
  apply scan_of_t19 4841862481
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4841862481_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4841862481_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4841862481_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4841862481_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4841862481_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4841862481_17
  · exact ok_4841862481_18
private theorem ok_4853836261_0 : scan19 4853836261 0 = true := by decide +kernel
private theorem ok_4853836261_3 : scan19 4853836261 3 = true := by decide +kernel
private theorem ok_4853836261_7 : scan19 4853836261 7 = true := by decide +kernel
private theorem ok_4853836261_8 : scan19 4853836261 8 = true := by decide +kernel
private theorem ok_4853836261_9 : scan19 4853836261 9 = true := by decide +kernel
private theorem ok_4853836261_12 : scan19 4853836261 12 = true := by decide +kernel
private theorem ok_4853836261_17 : scan19 4853836261 17 = true := by decide +kernel
private theorem ok_4853836261 : scan restMasks prefixMod 4853836261 = true := by
  apply scan_of_t19 4853836261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4853836261_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4853836261_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4853836261_7
  · exact ok_4853836261_8
  · exact ok_4853836261_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4853836261_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4853836261_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4858013161_1 : scan19 4858013161 1 = true := by decide +kernel
private theorem ok_4858013161_6 : scan19 4858013161 6 = true := by decide +kernel
private theorem ok_4858013161_8 : scan19 4858013161 8 = true := by decide +kernel
private theorem ok_4858013161_11 : scan19 4858013161 11 = true := by decide +kernel
private theorem ok_4858013161_15 : scan19 4858013161 15 = true := by decide +kernel
private theorem ok_4858013161_16 : scan19 4858013161 16 = true := by decide +kernel
private theorem ok_4858013161_17 : scan19 4858013161 17 = true := by decide +kernel
private theorem ok_4858013161 : scan restMasks prefixMod 4858013161 = true := by
  apply scan_of_t19 4858013161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4858013161_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4858013161_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4858013161_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4858013161_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4858013161_15
  · exact ok_4858013161_16
  · exact ok_4858013161_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4878897661_0 : scan19 4878897661 0 = true := by decide +kernel
private theorem ok_4878897661_3 : scan19 4878897661 3 = true := by decide +kernel
private theorem ok_4878897661_8 : scan19 4878897661 8 = true := by decide +kernel
private theorem ok_4878897661_10 : scan19 4878897661 10 = true := by decide +kernel
private theorem ok_4878897661_13 : scan19 4878897661 13 = true := by decide +kernel
private theorem ok_4878897661_17 : scan19 4878897661 17 = true := by decide +kernel
private theorem ok_4878897661_18 : scan19 4878897661 18 = true := by decide +kernel
private theorem ok_4878897661 : scan restMasks prefixMod 4878897661 = true := by
  apply scan_of_t19 4878897661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4878897661_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4878897661_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4878897661_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4878897661_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4878897661_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4878897661_17
  · exact ok_4878897661_18
private theorem ok_4898668321_1 : scan19 4898668321 1 = true := by decide +kernel
private theorem ok_4898668321_4 : scan19 4898668321 4 = true := by decide +kernel
private theorem ok_4898668321_8 : scan19 4898668321 8 = true := by decide +kernel
private theorem ok_4898668321_9 : scan19 4898668321 9 = true := by decide +kernel
private theorem ok_4898668321_10 : scan19 4898668321 10 = true := by decide +kernel
private theorem ok_4898668321_13 : scan19 4898668321 13 = true := by decide +kernel
private theorem ok_4898668321_18 : scan19 4898668321 18 = true := by decide +kernel
private theorem ok_4898668321 : scan restMasks prefixMod 4898668321 = true := by
  apply scan_of_t19 4898668321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4898668321_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4898668321_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4898668321_8
  · exact ok_4898668321_9
  · exact ok_4898668321_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4898668321_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4898668321_18
private theorem ok_4905908281_4 : scan19 4905908281 4 = true := by decide +kernel
private theorem ok_4905908281_6 : scan19 4905908281 6 = true := by decide +kernel
private theorem ok_4905908281_9 : scan19 4905908281 9 = true := by decide +kernel
private theorem ok_4905908281_13 : scan19 4905908281 13 = true := by decide +kernel
private theorem ok_4905908281_14 : scan19 4905908281 14 = true := by decide +kernel
private theorem ok_4905908281_15 : scan19 4905908281 15 = true := by decide +kernel
private theorem ok_4905908281_18 : scan19 4905908281 18 = true := by decide +kernel
private theorem ok_4905908281 : scan restMasks prefixMod 4905908281 = true := by
  apply scan_of_t19 4905908281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4905908281_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4905908281_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4905908281_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4905908281_13
  · exact ok_4905908281_14
  · exact ok_4905908281_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4905908281_18
private theorem ok_4917882061_3 : scan19 4917882061 3 = true := by decide +kernel
private theorem ok_4917882061_4 : scan19 4917882061 4 = true := by decide +kernel
private theorem ok_4917882061_5 : scan19 4917882061 5 = true := by decide +kernel
private theorem ok_4917882061_8 : scan19 4917882061 8 = true := by decide +kernel
private theorem ok_4917882061_13 : scan19 4917882061 13 = true := by decide +kernel
private theorem ok_4917882061_15 : scan19 4917882061 15 = true := by decide +kernel
private theorem ok_4917882061_18 : scan19 4917882061 18 = true := by decide +kernel
private theorem ok_4917882061 : scan restMasks prefixMod 4917882061 = true := by
  apply scan_of_t19 4917882061
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4917882061_3
  · exact ok_4917882061_4
  · exact ok_4917882061_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4917882061_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4917882061_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4917882061_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4917882061_18
private theorem ok_4922058961_2 : scan19 4922058961 2 = true := by decide +kernel
private theorem ok_4922058961_4 : scan19 4922058961 4 = true := by decide +kernel
private theorem ok_4922058961_7 : scan19 4922058961 7 = true := by decide +kernel
private theorem ok_4922058961_11 : scan19 4922058961 11 = true := by decide +kernel
private theorem ok_4922058961_12 : scan19 4922058961 12 = true := by decide +kernel
private theorem ok_4922058961_13 : scan19 4922058961 13 = true := by decide +kernel
private theorem ok_4922058961_16 : scan19 4922058961 16 = true := by decide +kernel
private theorem ok_4922058961 : scan restMasks prefixMod 4922058961 = true := by
  apply scan_of_t19 4922058961
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4922058961_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4922058961_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4922058961_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4922058961_11
  · exact ok_4922058961_12
  · exact ok_4922058961_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4922058961_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4950740341_0 : scan19 4950740341 0 = true := by decide +kernel
private theorem ok_4950740341_5 : scan19 4950740341 5 = true := by decide +kernel
private theorem ok_4950740341_7 : scan19 4950740341 7 = true := by decide +kernel
private theorem ok_4950740341_10 : scan19 4950740341 10 = true := by decide +kernel
private theorem ok_4950740341_14 : scan19 4950740341 14 = true := by decide +kernel
private theorem ok_4950740341_15 : scan19 4950740341 15 = true := by decide +kernel
private theorem ok_4950740341_16 : scan19 4950740341 16 = true := by decide +kernel
private theorem ok_4950740341 : scan restMasks prefixMod 4950740341 = true := by
  apply scan_of_t19 4950740341
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4950740341_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4950740341_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4950740341_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4950740341_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4950740341_14
  · exact ok_4950740341_15
  · exact ok_4950740341_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4957144921_2 : scan19 4957144921 2 = true := by decide +kernel
private theorem ok_4957144921_6 : scan19 4957144921 6 = true := by decide +kernel
private theorem ok_4957144921_7 : scan19 4957144921 7 = true := by decide +kernel
private theorem ok_4957144921_8 : scan19 4957144921 8 = true := by decide +kernel
private theorem ok_4957144921_11 : scan19 4957144921 11 = true := by decide +kernel
private theorem ok_4957144921_16 : scan19 4957144921 16 = true := by decide +kernel
private theorem ok_4957144921_18 : scan19 4957144921 18 = true := by decide +kernel
private theorem ok_4957144921 : scan restMasks prefixMod 4957144921 = true := by
  apply scan_of_t19 4957144921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4957144921_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4957144921_6
  · exact ok_4957144921_7
  · exact ok_4957144921_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4957144921_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4957144921_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4957144921_18
private theorem ok_4966891021_3 : scan19 4966891021 3 = true := by decide +kernel
private theorem ok_4966891021_5 : scan19 4966891021 5 = true := by decide +kernel
private theorem ok_4966891021_8 : scan19 4966891021 8 = true := by decide +kernel
private theorem ok_4966891021_12 : scan19 4966891021 12 = true := by decide +kernel
private theorem ok_4966891021_13 : scan19 4966891021 13 = true := by decide +kernel
private theorem ok_4966891021_14 : scan19 4966891021 14 = true := by decide +kernel
private theorem ok_4966891021_17 : scan19 4966891021 17 = true := by decide +kernel
private theorem ok_4966891021 : scan restMasks prefixMod 4966891021 = true := by
  apply scan_of_t19 4966891021
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4966891021_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4966891021_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4966891021_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4966891021_12
  · exact ok_4966891021_13
  · exact ok_4966891021_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4966891021_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4969118701_1 : scan19 4969118701 1 = true := by decide +kernel
private theorem ok_4969118701_6 : scan19 4969118701 6 = true := by decide +kernel
private theorem ok_4969118701_8 : scan19 4969118701 8 = true := by decide +kernel
private theorem ok_4969118701_11 : scan19 4969118701 11 = true := by decide +kernel
private theorem ok_4969118701_15 : scan19 4969118701 15 = true := by decide +kernel
private theorem ok_4969118701_16 : scan19 4969118701 16 = true := by decide +kernel
private theorem ok_4969118701_17 : scan19 4969118701 17 = true := by decide +kernel
private theorem ok_4969118701 : scan restMasks prefixMod 4969118701 = true := by
  apply scan_of_t19 4969118701
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4969118701_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4969118701_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4969118701_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4969118701_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4969118701_15
  · exact ok_4969118701_16
  · exact ok_4969118701_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4973295601_0 : scan19 4973295601 0 = true := by decide +kernel
private theorem ok_4973295601_4 : scan19 4973295601 4 = true := by decide +kernel
private theorem ok_4973295601_5 : scan19 4973295601 5 = true := by decide +kernel
private theorem ok_4973295601_6 : scan19 4973295601 6 = true := by decide +kernel
private theorem ok_4973295601_9 : scan19 4973295601 9 = true := by decide +kernel
private theorem ok_4973295601_14 : scan19 4973295601 14 = true := by decide +kernel
private theorem ok_4973295601_16 : scan19 4973295601 16 = true := by decide +kernel
private theorem ok_4973295601 : scan restMasks prefixMod 4973295601 = true := by
  apply scan_of_t19 4973295601
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4973295601_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4973295601_4
  · exact ok_4973295601_5
  · exact ok_4973295601_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4973295601_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4973295601_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4973295601_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4974966361_2 : scan19 4974966361 2 = true := by decide +kernel
private theorem ok_4974966361_4 : scan19 4974966361 4 = true := by decide +kernel
private theorem ok_4974966361_7 : scan19 4974966361 7 = true := by decide +kernel
private theorem ok_4974966361_11 : scan19 4974966361 11 = true := by decide +kernel
private theorem ok_4974966361_12 : scan19 4974966361 12 = true := by decide +kernel
private theorem ok_4974966361_13 : scan19 4974966361 13 = true := by decide +kernel
private theorem ok_4974966361_16 : scan19 4974966361 16 = true := by decide +kernel
private theorem ok_4974966361 : scan restMasks prefixMod 4974966361 = true := by
  apply scan_of_t19 4974966361
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4974966361_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4974966361_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4974966361_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4974966361_11
  · exact ok_4974966361_12
  · exact ok_4974966361_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4974966361_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5014786141_1 : scan19 5014786141 1 = true := by decide +kernel
private theorem ok_5014786141_3 : scan19 5014786141 3 = true := by decide +kernel
private theorem ok_5014786141_6 : scan19 5014786141 6 = true := by decide +kernel
private theorem ok_5014786141_10 : scan19 5014786141 10 = true := by decide +kernel
private theorem ok_5014786141_11 : scan19 5014786141 11 = true := by decide +kernel
private theorem ok_5014786141_12 : scan19 5014786141 12 = true := by decide +kernel
private theorem ok_5014786141_15 : scan19 5014786141 15 = true := by decide +kernel
private theorem ok_5014786141 : scan restMasks prefixMod 5014786141 = true := by
  apply scan_of_t19 5014786141
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5014786141_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5014786141_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5014786141_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5014786141_10
  · exact ok_5014786141_11
  · exact ok_5014786141_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5014786141_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5019798421_3 : scan19 5019798421 3 = true := by decide +kernel
private theorem ok_5019798421_5 : scan19 5019798421 5 = true := by decide +kernel
private theorem ok_5019798421_8 : scan19 5019798421 8 = true := by decide +kernel
private theorem ok_5019798421_12 : scan19 5019798421 12 = true := by decide +kernel
private theorem ok_5019798421_13 : scan19 5019798421 13 = true := by decide +kernel
private theorem ok_5019798421_14 : scan19 5019798421 14 = true := by decide +kernel
private theorem ok_5019798421_17 : scan19 5019798421 17 = true := by decide +kernel
private theorem ok_5019798421 : scan restMasks prefixMod 5019798421 = true := by
  apply scan_of_t19 5019798421
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5019798421_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5019798421_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5019798421_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5019798421_12
  · exact ok_5019798421_13
  · exact ok_5019798421_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5019798421_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5021190721_2 : scan19 5021190721 2 = true := by decide +kernel
private theorem ok_5021190721_3 : scan19 5021190721 3 = true := by decide +kernel
private theorem ok_5021190721_4 : scan19 5021190721 4 = true := by decide +kernel
private theorem ok_5021190721_7 : scan19 5021190721 7 = true := by decide +kernel
private theorem ok_5021190721_12 : scan19 5021190721 12 = true := by decide +kernel
private theorem ok_5021190721_14 : scan19 5021190721 14 = true := by decide +kernel
private theorem ok_5021190721_17 : scan19 5021190721 17 = true := by decide +kernel
private theorem ok_5021190721 : scan restMasks prefixMod 5021190721 = true := by
  apply scan_of_t19 5021190721
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5021190721_2
  · exact ok_5021190721_3
  · exact ok_5021190721_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5021190721_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5021190721_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5021190721_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5021190721_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5043745981_2 : scan19 5043745981 2 = true := by decide +kernel
private theorem ok_5043745981_4 : scan19 5043745981 4 = true := by decide +kernel
private theorem ok_5043745981_7 : scan19 5043745981 7 = true := by decide +kernel
private theorem ok_5043745981_11 : scan19 5043745981 11 = true := by decide +kernel
private theorem ok_5043745981_12 : scan19 5043745981 12 = true := by decide +kernel
private theorem ok_5043745981_13 : scan19 5043745981 13 = true := by decide +kernel
private theorem ok_5043745981_16 : scan19 5043745981 16 = true := by decide +kernel
private theorem ok_5043745981 : scan restMasks prefixMod 5043745981 = true := by
  apply scan_of_t19 5043745981
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5043745981_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5043745981_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5043745981_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5043745981_11
  · exact ok_5043745981_12
  · exact ok_5043745981_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5043745981_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5045416741_0 : scan19 5045416741 0 = true := by decide +kernel
private theorem ok_5045416741_1 : scan19 5045416741 1 = true := by decide +kernel
private theorem ok_5045416741_4 : scan19 5045416741 4 = true := by decide +kernel
private theorem ok_5045416741_9 : scan19 5045416741 9 = true := by decide +kernel
private theorem ok_5045416741_11 : scan19 5045416741 11 = true := by decide +kernel
private theorem ok_5045416741_14 : scan19 5045416741 14 = true := by decide +kernel
private theorem ok_5045416741_18 : scan19 5045416741 18 = true := by decide +kernel
private theorem ok_5045416741 : scan restMasks prefixMod 5045416741 = true := by
  apply scan_of_t19 5045416741
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5045416741_0
  · exact ok_5045416741_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5045416741_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5045416741_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5045416741_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5045416741_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5045416741_18
private theorem ok_5056555141_0 : scan19 5056555141 0 = true := by decide +kernel
private theorem ok_5056555141_5 : scan19 5056555141 5 = true := by decide +kernel
private theorem ok_5056555141_7 : scan19 5056555141 7 = true := by decide +kernel
private theorem ok_5056555141_10 : scan19 5056555141 10 = true := by decide +kernel
private theorem ok_5056555141_14 : scan19 5056555141 14 = true := by decide +kernel
private theorem ok_5056555141_15 : scan19 5056555141 15 = true := by decide +kernel
private theorem ok_5056555141_16 : scan19 5056555141 16 = true := by decide +kernel
private theorem ok_5056555141 : scan restMasks prefixMod 5056555141 = true := by
  apply scan_of_t19 5056555141
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5056555141_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5056555141_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5056555141_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5056555141_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5056555141_14
  · exact ok_5056555141_15
  · exact ok_5056555141_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5090248801_0 : scan19 5090248801 0 = true := by decide +kernel
private theorem ok_5090248801_1 : scan19 5090248801 1 = true := by decide +kernel
private theorem ok_5090248801_2 : scan19 5090248801 2 = true := by decide +kernel
private theorem ok_5090248801_5 : scan19 5090248801 5 = true := by decide +kernel
private theorem ok_5090248801_10 : scan19 5090248801 10 = true := by decide +kernel
private theorem ok_5090248801_12 : scan19 5090248801 12 = true := by decide +kernel
private theorem ok_5090248801_15 : scan19 5090248801 15 = true := by decide +kernel
private theorem ok_5090248801 : scan restMasks prefixMod 5090248801 = true := by
  apply scan_of_t19 5090248801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5090248801_0
  · exact ok_5090248801_1
  · exact ok_5090248801_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5090248801_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5090248801_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5090248801_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5090248801_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5091641101_0 : scan19 5091641101 0 = true := by decide +kernel
private theorem ok_5091641101_2 : scan19 5091641101 2 = true := by decide +kernel
private theorem ok_5091641101_5 : scan19 5091641101 5 = true := by decide +kernel
private theorem ok_5091641101_9 : scan19 5091641101 9 = true := by decide +kernel
private theorem ok_5091641101_10 : scan19 5091641101 10 = true := by decide +kernel
private theorem ok_5091641101_11 : scan19 5091641101 11 = true := by decide +kernel
private theorem ok_5091641101_14 : scan19 5091641101 14 = true := by decide +kernel
private theorem ok_5091641101 : scan restMasks prefixMod 5091641101 = true := by
  apply scan_of_t19 5091641101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5091641101_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5091641101_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5091641101_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5091641101_9
  · exact ok_5091641101_10
  · exact ok_5091641101_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5091641101_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5103614881_0 : scan19 5103614881 0 = true := by decide +kernel
private theorem ok_5103614881_1 : scan19 5103614881 1 = true := by decide +kernel
private theorem ok_5103614881_4 : scan19 5103614881 4 = true := by decide +kernel
private theorem ok_5103614881_9 : scan19 5103614881 9 = true := by decide +kernel
private theorem ok_5103614881_11 : scan19 5103614881 11 = true := by decide +kernel
private theorem ok_5103614881_14 : scan19 5103614881 14 = true := by decide +kernel
private theorem ok_5103614881_18 : scan19 5103614881 18 = true := by decide +kernel
private theorem ok_5103614881 : scan restMasks prefixMod 5103614881 = true := by
  apply scan_of_t19 5103614881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5103614881_0
  · exact ok_5103614881_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5103614881_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5103614881_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5103614881_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5103614881_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5103614881_18

def shardList12 : List ℕ := [4834065601,4841862481,4853836261,4858013161,4878897661,4898668321,4905908281,4917882061,4922058961,4950740341,4957144921,4966891021,4969118701,4973295601,4974966361,5014786141,5019798421,5021190721,5043745981,5045416741,5056555141,5090248801,5091641101,5103614881]
theorem shard12_ok : shardList12.all (scan restMasks prefixMod) = true := by
  simp only [shardList12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_4834065601, ok_4841862481, ok_4853836261, ok_4858013161, ok_4878897661, ok_4898668321, ok_4905908281, ok_4917882061, ok_4922058961, ok_4950740341, ok_4957144921, ok_4966891021, ok_4969118701, ok_4973295601, ok_4974966361, ok_5014786141, ok_5019798421, ok_5021190721, ok_5043745981, ok_5045416741, ok_5056555141, ok_5090248801, ok_5091641101, ok_5103614881⟩

end SierpinskiBitmapRange19
