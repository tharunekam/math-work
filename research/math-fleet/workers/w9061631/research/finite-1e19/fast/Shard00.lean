import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard00 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_1_0 : scan19 1 0 = true := by decide +kernel
private theorem ok_1_4 : scan19 1 4 = true := by decide +kernel
private theorem ok_1_5 : scan19 1 5 = true := by decide +kernel
private theorem ok_1_6 : scan19 1 6 = true := by decide +kernel
private theorem ok_1_9 : scan19 1 9 = true := by decide +kernel
private theorem ok_1_14 : scan19 1 14 = true := by decide +kernel
private theorem ok_1_16 : scan19 1 16 = true := by decide +kernel
private theorem ok_1 : scan restMasks prefixMod 1 = true := by
  apply scan_of_t19 1
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1_4
  · exact ok_1_5
  · exact ok_1_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_12809161_0 : scan19 12809161 0 = true := by decide +kernel
private theorem ok_12809161_3 : scan19 12809161 3 = true := by decide +kernel
private theorem ok_12809161_7 : scan19 12809161 7 = true := by decide +kernel
private theorem ok_12809161_8 : scan19 12809161 8 = true := by decide +kernel
private theorem ok_12809161_9 : scan19 12809161 9 = true := by decide +kernel
private theorem ok_12809161_12 : scan19 12809161 12 = true := by decide +kernel
private theorem ok_12809161_17 : scan19 12809161 17 = true := by decide +kernel
private theorem ok_12809161 : scan restMasks prefixMod 12809161 = true := by
  apply scan_of_t19 12809161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_12809161_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_12809161_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_12809161_7
  · exact ok_12809161_8
  · exact ok_12809161_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_12809161_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_12809161_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_16150681_2 : scan19 16150681 2 = true := by decide +kernel
private theorem ok_16150681_3 : scan19 16150681 3 = true := by decide +kernel
private theorem ok_16150681_4 : scan19 16150681 4 = true := by decide +kernel
private theorem ok_16150681_7 : scan19 16150681 7 = true := by decide +kernel
private theorem ok_16150681_12 : scan19 16150681 12 = true := by decide +kernel
private theorem ok_16150681_14 : scan19 16150681 14 = true := by decide +kernel
private theorem ok_16150681_17 : scan19 16150681 17 = true := by decide +kernel
private theorem ok_16150681 : scan restMasks prefixMod 16150681 = true := by
  apply scan_of_t19 16150681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_16150681_2
  · exact ok_16150681_3
  · exact ok_16150681_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_16150681_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_16150681_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_16150681_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_16150681_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_24782941_2 : scan19 24782941 2 = true := by decide +kernel
private theorem ok_24782941_7 : scan19 24782941 7 = true := by decide +kernel
private theorem ok_24782941_9 : scan19 24782941 9 = true := by decide +kernel
private theorem ok_24782941_12 : scan19 24782941 12 = true := by decide +kernel
private theorem ok_24782941_16 : scan19 24782941 16 = true := by decide +kernel
private theorem ok_24782941_17 : scan19 24782941 17 = true := by decide +kernel
private theorem ok_24782941_18 : scan19 24782941 18 = true := by decide +kernel
private theorem ok_24782941 : scan restMasks prefixMod 24782941 = true := by
  apply scan_of_t19 24782941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_24782941_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_24782941_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_24782941_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_24782941_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_24782941_16
  · exact ok_24782941_17
  · exact ok_24782941_18
private theorem ok_41769001_1 : scan19 41769001 1 = true := by decide +kernel
private theorem ok_41769001_4 : scan19 41769001 4 = true := by decide +kernel
private theorem ok_41769001_8 : scan19 41769001 8 = true := by decide +kernel
private theorem ok_41769001_9 : scan19 41769001 9 = true := by decide +kernel
private theorem ok_41769001_10 : scan19 41769001 10 = true := by decide +kernel
private theorem ok_41769001_13 : scan19 41769001 13 = true := by decide +kernel
private theorem ok_41769001_18 : scan19 41769001 18 = true := by decide +kernel
private theorem ok_41769001 : scan restMasks prefixMod 41769001 = true := by
  apply scan_of_t19 41769001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_41769001_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_41769001_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_41769001_8
  · exact ok_41769001_9
  · exact ok_41769001_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_41769001_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_41769001_18
private theorem ok_69615001_0 : scan19 69615001 0 = true := by decide +kernel
private theorem ok_69615001_3 : scan19 69615001 3 = true := by decide +kernel
private theorem ok_69615001_8 : scan19 69615001 8 = true := by decide +kernel
private theorem ok_69615001_10 : scan19 69615001 10 = true := by decide +kernel
private theorem ok_69615001_13 : scan19 69615001 13 = true := by decide +kernel
private theorem ok_69615001_17 : scan19 69615001 17 = true := by decide +kernel
private theorem ok_69615001_18 : scan19 69615001 18 = true := by decide +kernel
private theorem ok_69615001 : scan restMasks prefixMod 69615001 = true := by
  apply scan_of_t19 69615001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_69615001_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_69615001_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_69615001_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_69615001_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_69615001_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_69615001_17
  · exact ok_69615001_18
private theorem ok_75462661_4 : scan19 75462661 4 = true := by decide +kernel
private theorem ok_75462661_6 : scan19 75462661 6 = true := by decide +kernel
private theorem ok_75462661_9 : scan19 75462661 9 = true := by decide +kernel
private theorem ok_75462661_13 : scan19 75462661 13 = true := by decide +kernel
private theorem ok_75462661_14 : scan19 75462661 14 = true := by decide +kernel
private theorem ok_75462661_15 : scan19 75462661 15 = true := by decide +kernel
private theorem ok_75462661_18 : scan19 75462661 18 = true := by decide +kernel
private theorem ok_75462661 : scan restMasks prefixMod 75462661 = true := by
  apply scan_of_t19 75462661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_75462661_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_75462661_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_75462661_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_75462661_13
  · exact ok_75462661_14
  · exact ok_75462661_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_75462661_18
private theorem ok_101637901_1 : scan19 101637901 1 = true := by decide +kernel
private theorem ok_101637901_6 : scan19 101637901 6 = true := by decide +kernel
private theorem ok_101637901_8 : scan19 101637901 8 = true := by decide +kernel
private theorem ok_101637901_11 : scan19 101637901 11 = true := by decide +kernel
private theorem ok_101637901_15 : scan19 101637901 15 = true := by decide +kernel
private theorem ok_101637901_16 : scan19 101637901 16 = true := by decide +kernel
private theorem ok_101637901_17 : scan19 101637901 17 = true := by decide +kernel
private theorem ok_101637901 : scan restMasks prefixMod 101637901 = true := by
  apply scan_of_t19 101637901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_101637901_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_101637901_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_101637901_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_101637901_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_101637901_15
  · exact ok_101637901_16
  · exact ok_101637901_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_144242281_4 : scan19 144242281 4 = true := by decide +kernel
private theorem ok_144242281_6 : scan19 144242281 6 = true := by decide +kernel
private theorem ok_144242281_9 : scan19 144242281 9 = true := by decide +kernel
private theorem ok_144242281_13 : scan19 144242281 13 = true := by decide +kernel
private theorem ok_144242281_14 : scan19 144242281 14 = true := by decide +kernel
private theorem ok_144242281_15 : scan19 144242281 15 = true := by decide +kernel
private theorem ok_144242281_18 : scan19 144242281 18 = true := by decide +kernel
private theorem ok_144242281 : scan restMasks prefixMod 144242281 = true := by
  apply scan_of_t19 144242281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_144242281_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_144242281_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_144242281_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_144242281_13
  · exact ok_144242281_14
  · exact ok_144242281_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_144242281_18
private theorem ok_147305341_1 : scan19 147305341 1 = true := by decide +kernel
private theorem ok_147305341_3 : scan19 147305341 3 = true := by decide +kernel
private theorem ok_147305341_6 : scan19 147305341 6 = true := by decide +kernel
private theorem ok_147305341_10 : scan19 147305341 10 = true := by decide +kernel
private theorem ok_147305341_11 : scan19 147305341 11 = true := by decide +kernel
private theorem ok_147305341_12 : scan19 147305341 12 = true := by decide +kernel
private theorem ok_147305341_15 : scan19 147305341 15 = true := by decide +kernel
private theorem ok_147305341 : scan restMasks prefixMod 147305341 = true := by
  apply scan_of_t19 147305341
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_147305341_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_147305341_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_147305341_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_147305341_10
  · exact ok_147305341_11
  · exact ok_147305341_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_147305341_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_152317621_3 : scan19 152317621 3 = true := by decide +kernel
private theorem ok_152317621_5 : scan19 152317621 5 = true := by decide +kernel
private theorem ok_152317621_8 : scan19 152317621 8 = true := by decide +kernel
private theorem ok_152317621_12 : scan19 152317621 12 = true := by decide +kernel
private theorem ok_152317621_13 : scan19 152317621 13 = true := by decide +kernel
private theorem ok_152317621_14 : scan19 152317621 14 = true := by decide +kernel
private theorem ok_152317621_17 : scan19 152317621 17 = true := by decide +kernel
private theorem ok_152317621 : scan restMasks prefixMod 152317621 = true := by
  apply scan_of_t19 152317621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_152317621_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_152317621_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_152317621_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_152317621_12
  · exact ok_152317621_13
  · exact ok_152317621_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_152317621_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_192137401_2 : scan19 192137401 2 = true := by decide +kernel
private theorem ok_192137401_4 : scan19 192137401 4 = true := by decide +kernel
private theorem ok_192137401_7 : scan19 192137401 7 = true := by decide +kernel
private theorem ok_192137401_11 : scan19 192137401 11 = true := by decide +kernel
private theorem ok_192137401_12 : scan19 192137401 12 = true := by decide +kernel
private theorem ok_192137401_13 : scan19 192137401 13 = true := by decide +kernel
private theorem ok_192137401_16 : scan19 192137401 16 = true := by decide +kernel
private theorem ok_192137401 : scan restMasks prefixMod 192137401 = true := by
  apply scan_of_t19 192137401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_192137401_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_192137401_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_192137401_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_192137401_11
  · exact ok_192137401_12
  · exact ok_192137401_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_192137401_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_216363421_1 : scan19 216363421 1 = true := by decide +kernel
private theorem ok_216363421_4 : scan19 216363421 4 = true := by decide +kernel
private theorem ok_216363421_8 : scan19 216363421 8 = true := by decide +kernel
private theorem ok_216363421_9 : scan19 216363421 9 = true := by decide +kernel
private theorem ok_216363421_10 : scan19 216363421 10 = true := by decide +kernel
private theorem ok_216363421_13 : scan19 216363421 13 = true := by decide +kernel
private theorem ok_216363421_18 : scan19 216363421 18 = true := by decide +kernel
private theorem ok_216363421 : scan restMasks prefixMod 216363421 = true := by
  apply scan_of_t19 216363421
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_216363421_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_216363421_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_216363421_8
  · exact ok_216363421_9
  · exact ok_216363421_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_216363421_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_216363421_18
private theorem ok_216920341_0 : scan19 216920341 0 = true := by decide +kernel
private theorem ok_216920341_4 : scan19 216920341 4 = true := by decide +kernel
private theorem ok_216920341_5 : scan19 216920341 5 = true := by decide +kernel
private theorem ok_216920341_6 : scan19 216920341 6 = true := by decide +kernel
private theorem ok_216920341_9 : scan19 216920341 9 = true := by decide +kernel
private theorem ok_216920341_14 : scan19 216920341 14 = true := by decide +kernel
private theorem ok_216920341_16 : scan19 216920341 16 = true := by decide +kernel
private theorem ok_216920341 : scan restMasks prefixMod 216920341 = true := by
  apply scan_of_t19 216920341
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_216920341_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_216920341_4
  · exact ok_216920341_5
  · exact ok_216920341_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_216920341_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_216920341_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_216920341_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_227501821_0 : scan19 227501821 0 = true := by decide +kernel
private theorem ok_227501821_4 : scan19 227501821 4 = true := by decide +kernel
private theorem ok_227501821_5 : scan19 227501821 5 = true := by decide +kernel
private theorem ok_227501821_6 : scan19 227501821 6 = true := by decide +kernel
private theorem ok_227501821_9 : scan19 227501821 9 = true := by decide +kernel
private theorem ok_227501821_14 : scan19 227501821 14 = true := by decide +kernel
private theorem ok_227501821_16 : scan19 227501821 16 = true := by decide +kernel
private theorem ok_227501821 : scan restMasks prefixMod 227501821 = true := by
  apply scan_of_t19 227501821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_227501821_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_227501821_4
  · exact ok_227501821_5
  · exact ok_227501821_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_227501821_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_227501821_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_227501821_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_236134081_0 : scan19 236134081 0 = true := by decide +kernel
private theorem ok_236134081_1 : scan19 236134081 1 = true := by decide +kernel
private theorem ok_236134081_4 : scan19 236134081 4 = true := by decide +kernel
private theorem ok_236134081_9 : scan19 236134081 9 = true := by decide +kernel
private theorem ok_236134081_11 : scan19 236134081 11 = true := by decide +kernel
private theorem ok_236134081_14 : scan19 236134081 14 = true := by decide +kernel
private theorem ok_236134081_18 : scan19 236134081 18 = true := by decide +kernel
private theorem ok_236134081 : scan restMasks prefixMod 236134081 = true := by
  apply scan_of_t19 236134081
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_236134081_0
  · exact ok_236134081_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_236134081_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_236134081_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_236134081_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_236134081_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_236134081_18
private theorem ok_261195481_0 : scan19 261195481 0 = true := by decide +kernel
private theorem ok_261195481_2 : scan19 261195481 2 = true := by decide +kernel
private theorem ok_261195481_5 : scan19 261195481 5 = true := by decide +kernel
private theorem ok_261195481_9 : scan19 261195481 9 = true := by decide +kernel
private theorem ok_261195481_10 : scan19 261195481 10 = true := by decide +kernel
private theorem ok_261195481_11 : scan19 261195481 11 = true := by decide +kernel
private theorem ok_261195481_14 : scan19 261195481 14 = true := by decide +kernel
private theorem ok_261195481 : scan restMasks prefixMod 261195481 = true := by
  apply scan_of_t19 261195481
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_261195481_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_261195481_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_261195481_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_261195481_9
  · exact ok_261195481_10
  · exact ok_261195481_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_261195481_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_280966141_0 : scan19 280966141 0 = true := by decide +kernel
private theorem ok_280966141_1 : scan19 280966141 1 = true := by decide +kernel
private theorem ok_280966141_2 : scan19 280966141 2 = true := by decide +kernel
private theorem ok_280966141_5 : scan19 280966141 5 = true := by decide +kernel
private theorem ok_280966141_10 : scan19 280966141 10 = true := by decide +kernel
private theorem ok_280966141_12 : scan19 280966141 12 = true := by decide +kernel
private theorem ok_280966141_15 : scan19 280966141 15 = true := by decide +kernel
private theorem ok_280966141 : scan restMasks prefixMod 280966141 = true := by
  apply scan_of_t19 280966141
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_280966141_0
  · exact ok_280966141_1
  · exact ok_280966141_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_280966141_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_280966141_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_280966141_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_280966141_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_287370721_2 : scan19 287370721 2 = true := by decide +kernel
private theorem ok_287370721_4 : scan19 287370721 4 = true := by decide +kernel
private theorem ok_287370721_7 : scan19 287370721 7 = true := by decide +kernel
private theorem ok_287370721_11 : scan19 287370721 11 = true := by decide +kernel
private theorem ok_287370721_12 : scan19 287370721 12 = true := by decide +kernel
private theorem ok_287370721_13 : scan19 287370721 13 = true := by decide +kernel
private theorem ok_287370721_16 : scan19 287370721 16 = true := by decide +kernel
private theorem ok_287370721 : scan restMasks prefixMod 287370721 = true := by
  apply scan_of_t19 287370721
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_287370721_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_287370721_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_287370721_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_287370721_11
  · exact ok_287370721_12
  · exact ok_287370721_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_287370721_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_300179881_0 : scan19 300179881 0 = true := by decide +kernel
private theorem ok_300179881_5 : scan19 300179881 5 = true := by decide +kernel
private theorem ok_300179881_7 : scan19 300179881 7 = true := by decide +kernel
private theorem ok_300179881_10 : scan19 300179881 10 = true := by decide +kernel
private theorem ok_300179881_14 : scan19 300179881 14 = true := by decide +kernel
private theorem ok_300179881_15 : scan19 300179881 15 = true := by decide +kernel
private theorem ok_300179881_16 : scan19 300179881 16 = true := by decide +kernel
private theorem ok_300179881 : scan restMasks prefixMod 300179881 = true := by
  apply scan_of_t19 300179881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_300179881_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_300179881_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_300179881_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_300179881_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_300179881_14
  · exact ok_300179881_15
  · exact ok_300179881_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_333038161_2 : scan19 333038161 2 = true := by decide +kernel
private theorem ok_333038161_6 : scan19 333038161 6 = true := by decide +kernel
private theorem ok_333038161_7 : scan19 333038161 7 = true := by decide +kernel
private theorem ok_333038161_8 : scan19 333038161 8 = true := by decide +kernel
private theorem ok_333038161_11 : scan19 333038161 11 = true := by decide +kernel
private theorem ok_333038161_16 : scan19 333038161 16 = true := by decide +kernel
private theorem ok_333038161_18 : scan19 333038161 18 = true := by decide +kernel
private theorem ok_333038161 : scan restMasks prefixMod 333038161 = true := by
  apply scan_of_t19 333038161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_333038161_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_333038161_6
  · exact ok_333038161_7
  · exact ok_333038161_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_333038161_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_333038161_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_333038161_18
private theorem ok_338050441_1 : scan19 338050441 1 = true := by decide +kernel
private theorem ok_338050441_4 : scan19 338050441 4 = true := by decide +kernel
private theorem ok_338050441_8 : scan19 338050441 8 = true := by decide +kernel
private theorem ok_338050441_9 : scan19 338050441 9 = true := by decide +kernel
private theorem ok_338050441_10 : scan19 338050441 10 = true := by decide +kernel
private theorem ok_338050441_13 : scan19 338050441 13 = true := by decide +kernel
private theorem ok_338050441_18 : scan19 338050441 18 = true := by decide +kernel
private theorem ok_338050441 : scan restMasks prefixMod 338050441 = true := by
  apply scan_of_t19 338050441
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_338050441_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_338050441_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_338050441_8
  · exact ok_338050441_9
  · exact ok_338050441_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_338050441_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_338050441_18
private theorem ok_351416521_0 : scan19 351416521 0 = true := by decide +kernel
private theorem ok_351416521_3 : scan19 351416521 3 = true := by decide +kernel
private theorem ok_351416521_7 : scan19 351416521 7 = true := by decide +kernel
private theorem ok_351416521_8 : scan19 351416521 8 = true := by decide +kernel
private theorem ok_351416521_9 : scan19 351416521 9 = true := by decide +kernel
private theorem ok_351416521_12 : scan19 351416521 12 = true := by decide +kernel
private theorem ok_351416521_17 : scan19 351416521 17 = true := by decide +kernel
private theorem ok_351416521 : scan restMasks prefixMod 351416521 = true := by
  apply scan_of_t19 351416521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_351416521_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_351416521_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_351416521_7
  · exact ok_351416521_8
  · exact ok_351416521_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_351416521_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_351416521_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_387616321_4 : scan19 387616321 4 = true := by decide +kernel
private theorem ok_387616321_6 : scan19 387616321 6 = true := by decide +kernel
private theorem ok_387616321_9 : scan19 387616321 9 = true := by decide +kernel
private theorem ok_387616321_13 : scan19 387616321 13 = true := by decide +kernel
private theorem ok_387616321_14 : scan19 387616321 14 = true := by decide +kernel
private theorem ok_387616321_15 : scan19 387616321 15 = true := by decide +kernel
private theorem ok_387616321_18 : scan19 387616321 18 = true := by decide +kernel
private theorem ok_387616321 : scan restMasks prefixMod 387616321 = true := by
  apply scan_of_t19 387616321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_387616321_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_387616321_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_387616321_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_387616321_13
  · exact ok_387616321_14
  · exact ok_387616321_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_387616321_18

def shardList00 : List ℕ := [1,12809161,16150681,24782941,41769001,69615001,75462661,101637901,144242281,147305341,152317621,192137401,216363421,216920341,227501821,236134081,261195481,280966141,287370721,300179881,333038161,338050441,351416521,387616321]
theorem shard00_ok : shardList00.all (scan restMasks prefixMod) = true := by
  simp only [shardList00, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_1, ok_12809161, ok_16150681, ok_24782941, ok_41769001, ok_69615001, ok_75462661, ok_101637901, ok_144242281, ok_147305341, ok_152317621, ok_192137401, ok_216363421, ok_216920341, ok_227501821, ok_236134081, ok_261195481, ok_280966141, ok_287370721, ok_300179881, ok_333038161, ok_338050441, ok_351416521, ok_387616321⟩

end SierpinskiBitmapRange19
