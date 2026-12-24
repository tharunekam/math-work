import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard17 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_6781614841_3 : scan19 6781614841 3 = true := by decide +kernel
private theorem ok_6781614841_5 : scan19 6781614841 5 = true := by decide +kernel
private theorem ok_6781614841_8 : scan19 6781614841 8 = true := by decide +kernel
private theorem ok_6781614841_12 : scan19 6781614841 12 = true := by decide +kernel
private theorem ok_6781614841_13 : scan19 6781614841 13 = true := by decide +kernel
private theorem ok_6781614841_14 : scan19 6781614841 14 = true := by decide +kernel
private theorem ok_6781614841_17 : scan19 6781614841 17 = true := by decide +kernel
private theorem ok_6781614841 : scan restMasks prefixMod 6781614841 = true := by
  apply scan_of_t19 6781614841
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6781614841_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6781614841_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6781614841_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6781614841_12
  · exact ok_6781614841_13
  · exact ok_6781614841_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6781614841_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6814473121_0 : scan19 6814473121 0 = true := by decide +kernel
private theorem ok_6814473121_4 : scan19 6814473121 4 = true := by decide +kernel
private theorem ok_6814473121_5 : scan19 6814473121 5 = true := by decide +kernel
private theorem ok_6814473121_6 : scan19 6814473121 6 = true := by decide +kernel
private theorem ok_6814473121_9 : scan19 6814473121 9 = true := by decide +kernel
private theorem ok_6814473121_14 : scan19 6814473121 14 = true := by decide +kernel
private theorem ok_6814473121_16 : scan19 6814473121 16 = true := by decide +kernel
private theorem ok_6814473121 : scan restMasks prefixMod 6814473121 = true := by
  apply scan_of_t19 6814473121
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6814473121_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6814473121_4
  · exact ok_6814473121_5
  · exact ok_6814473121_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6814473121_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6814473121_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6814473121_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6826446901_4 : scan19 6826446901 4 = true := by decide +kernel
private theorem ok_6826446901_6 : scan19 6826446901 6 = true := by decide +kernel
private theorem ok_6826446901_9 : scan19 6826446901 9 = true := by decide +kernel
private theorem ok_6826446901_13 : scan19 6826446901 13 = true := by decide +kernel
private theorem ok_6826446901_14 : scan19 6826446901 14 = true := by decide +kernel
private theorem ok_6826446901_15 : scan19 6826446901 15 = true := by decide +kernel
private theorem ok_6826446901_18 : scan19 6826446901 18 = true := by decide +kernel
private theorem ok_6826446901 : scan restMasks prefixMod 6826446901 = true := by
  apply scan_of_t19 6826446901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6826446901_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6826446901_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6826446901_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6826446901_13
  · exact ok_6826446901_14
  · exact ok_6826446901_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6826446901_18
private theorem ok_6830623801_2 : scan19 6830623801 2 = true := by decide +kernel
private theorem ok_6830623801_3 : scan19 6830623801 3 = true := by decide +kernel
private theorem ok_6830623801_4 : scan19 6830623801 4 = true := by decide +kernel
private theorem ok_6830623801_7 : scan19 6830623801 7 = true := by decide +kernel
private theorem ok_6830623801_12 : scan19 6830623801 12 = true := by decide +kernel
private theorem ok_6830623801_14 : scan19 6830623801 14 = true := by decide +kernel
private theorem ok_6830623801_17 : scan19 6830623801 17 = true := by decide +kernel
private theorem ok_6830623801 : scan restMasks prefixMod 6830623801 = true := by
  apply scan_of_t19 6830623801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6830623801_2
  · exact ok_6830623801_3
  · exact ok_6830623801_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6830623801_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6830623801_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6830623801_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6830623801_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6833686861_0 : scan19 6833686861 0 = true := by decide +kernel
private theorem ok_6833686861_1 : scan19 6833686861 1 = true := by decide +kernel
private theorem ok_6833686861_4 : scan19 6833686861 4 = true := by decide +kernel
private theorem ok_6833686861_9 : scan19 6833686861 9 = true := by decide +kernel
private theorem ok_6833686861_11 : scan19 6833686861 11 = true := by decide +kernel
private theorem ok_6833686861_14 : scan19 6833686861 14 = true := by decide +kernel
private theorem ok_6833686861_18 : scan19 6833686861 18 = true := by decide +kernel
private theorem ok_6833686861 : scan restMasks prefixMod 6833686861 = true := by
  apply scan_of_t19 6833686861
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6833686861_0
  · exact ok_6833686861_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6833686861_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6833686861_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6833686861_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6833686861_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6833686861_18
private theorem ok_6849837541_2 : scan19 6849837541 2 = true := by decide +kernel
private theorem ok_6849837541_7 : scan19 6849837541 7 = true := by decide +kernel
private theorem ok_6849837541_9 : scan19 6849837541 9 = true := by decide +kernel
private theorem ok_6849837541_12 : scan19 6849837541 12 = true := by decide +kernel
private theorem ok_6849837541_16 : scan19 6849837541 16 = true := by decide +kernel
private theorem ok_6849837541_17 : scan19 6849837541 17 = true := by decide +kernel
private theorem ok_6849837541_18 : scan19 6849837541 18 = true := by decide +kernel
private theorem ok_6849837541 : scan restMasks prefixMod 6849837541 = true := by
  apply scan_of_t19 6849837541
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6849837541_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6849837541_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6849837541_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6849837541_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6849837541_16
  · exact ok_6849837541_17
  · exact ok_6849837541_18
private theorem ok_6877126621_1 : scan19 6877126621 1 = true := by decide +kernel
private theorem ok_6877126621_3 : scan19 6877126621 3 = true := by decide +kernel
private theorem ok_6877126621_6 : scan19 6877126621 6 = true := by decide +kernel
private theorem ok_6877126621_10 : scan19 6877126621 10 = true := by decide +kernel
private theorem ok_6877126621_11 : scan19 6877126621 11 = true := by decide +kernel
private theorem ok_6877126621_12 : scan19 6877126621 12 = true := by decide +kernel
private theorem ok_6877126621_15 : scan19 6877126621 15 = true := by decide +kernel
private theorem ok_6877126621 : scan restMasks prefixMod 6877126621 = true := by
  apply scan_of_t19 6877126621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6877126621_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6877126621_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6877126621_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6877126621_10
  · exact ok_6877126621_11
  · exact ok_6877126621_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6877126621_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6878518921_0 : scan19 6878518921 0 = true := by decide +kernel
private theorem ok_6878518921_1 : scan19 6878518921 1 = true := by decide +kernel
private theorem ok_6878518921_2 : scan19 6878518921 2 = true := by decide +kernel
private theorem ok_6878518921_5 : scan19 6878518921 5 = true := by decide +kernel
private theorem ok_6878518921_10 : scan19 6878518921 10 = true := by decide +kernel
private theorem ok_6878518921_12 : scan19 6878518921 12 = true := by decide +kernel
private theorem ok_6878518921_15 : scan19 6878518921 15 = true := by decide +kernel
private theorem ok_6878518921 : scan restMasks prefixMod 6878518921 = true := by
  apply scan_of_t19 6878518921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6878518921_0
  · exact ok_6878518921_1
  · exact ok_6878518921_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6878518921_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6878518921_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6878518921_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6878518921_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6884923501_2 : scan19 6884923501 2 = true := by decide +kernel
private theorem ok_6884923501_4 : scan19 6884923501 4 = true := by decide +kernel
private theorem ok_6884923501_7 : scan19 6884923501 7 = true := by decide +kernel
private theorem ok_6884923501_11 : scan19 6884923501 11 = true := by decide +kernel
private theorem ok_6884923501_12 : scan19 6884923501 12 = true := by decide +kernel
private theorem ok_6884923501_13 : scan19 6884923501 13 = true := by decide +kernel
private theorem ok_6884923501_16 : scan19 6884923501 16 = true := by decide +kernel
private theorem ok_6884923501 : scan restMasks prefixMod 6884923501 = true := by
  apply scan_of_t19 6884923501
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6884923501_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6884923501_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6884923501_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6884923501_11
  · exact ok_6884923501_12
  · exact ok_6884923501_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6884923501_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6894669601_0 : scan19 6894669601 0 = true := by decide +kernel
private theorem ok_6894669601_3 : scan19 6894669601 3 = true := by decide +kernel
private theorem ok_6894669601_8 : scan19 6894669601 8 = true := by decide +kernel
private theorem ok_6894669601_10 : scan19 6894669601 10 = true := by decide +kernel
private theorem ok_6894669601_13 : scan19 6894669601 13 = true := by decide +kernel
private theorem ok_6894669601_17 : scan19 6894669601 17 = true := by decide +kernel
private theorem ok_6894669601_18 : scan19 6894669601 18 = true := by decide +kernel
private theorem ok_6894669601 : scan restMasks prefixMod 6894669601 = true := by
  apply scan_of_t19 6894669601
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6894669601_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6894669601_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6894669601_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6894669601_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6894669601_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6894669601_17
  · exact ok_6894669601_18
private theorem ok_6896897281_1 : scan19 6896897281 1 = true := by decide +kernel
private theorem ok_6896897281_2 : scan19 6896897281 2 = true := by decide +kernel
private theorem ok_6896897281_3 : scan19 6896897281 3 = true := by decide +kernel
private theorem ok_6896897281_6 : scan19 6896897281 6 = true := by decide +kernel
private theorem ok_6896897281_11 : scan19 6896897281 11 = true := by decide +kernel
private theorem ok_6896897281_13 : scan19 6896897281 13 = true := by decide +kernel
private theorem ok_6896897281_16 : scan19 6896897281 16 = true := by decide +kernel
private theorem ok_6896897281 : scan restMasks prefixMod 6896897281 = true := by
  apply scan_of_t19 6896897281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6896897281_1
  · exact ok_6896897281_2
  · exact ok_6896897281_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6896897281_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6896897281_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6896897281_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6896897281_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6897732661_0 : scan19 6897732661 0 = true := by decide +kernel
private theorem ok_6897732661_5 : scan19 6897732661 5 = true := by decide +kernel
private theorem ok_6897732661_7 : scan19 6897732661 7 = true := by decide +kernel
private theorem ok_6897732661_10 : scan19 6897732661 10 = true := by decide +kernel
private theorem ok_6897732661_14 : scan19 6897732661 14 = true := by decide +kernel
private theorem ok_6897732661_15 : scan19 6897732661 15 = true := by decide +kernel
private theorem ok_6897732661_16 : scan19 6897732661 16 = true := by decide +kernel
private theorem ok_6897732661 : scan restMasks prefixMod 6897732661 = true := by
  apply scan_of_t19 6897732661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6897732661_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6897732661_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6897732661_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6897732661_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6897732661_14
  · exact ok_6897732661_15
  · exact ok_6897732661_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6901074181_0 : scan19 6901074181 0 = true := by decide +kernel
private theorem ok_6901074181_2 : scan19 6901074181 2 = true := by decide +kernel
private theorem ok_6901074181_5 : scan19 6901074181 5 = true := by decide +kernel
private theorem ok_6901074181_9 : scan19 6901074181 9 = true := by decide +kernel
private theorem ok_6901074181_10 : scan19 6901074181 10 = true := by decide +kernel
private theorem ok_6901074181_11 : scan19 6901074181 11 = true := by decide +kernel
private theorem ok_6901074181_14 : scan19 6901074181 14 = true := by decide +kernel
private theorem ok_6901074181 : scan restMasks prefixMod 6901074181 = true := by
  apply scan_of_t19 6901074181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6901074181_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6901074181_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6901074181_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6901074181_9
  · exact ok_6901074181_10
  · exact ok_6901074181_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6901074181_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6902744941_2 : scan19 6902744941 2 = true := by decide +kernel
private theorem ok_6902744941_7 : scan19 6902744941 7 = true := by decide +kernel
private theorem ok_6902744941_9 : scan19 6902744941 9 = true := by decide +kernel
private theorem ok_6902744941_12 : scan19 6902744941 12 = true := by decide +kernel
private theorem ok_6902744941_16 : scan19 6902744941 16 = true := by decide +kernel
private theorem ok_6902744941_17 : scan19 6902744941 17 = true := by decide +kernel
private theorem ok_6902744941_18 : scan19 6902744941 18 = true := by decide +kernel
private theorem ok_6902744941 : scan restMasks prefixMod 6902744941 = true := by
  apply scan_of_t19 6902744941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6902744941_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6902744941_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6902744941_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6902744941_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6902744941_16
  · exact ok_6902744941_17
  · exact ok_6902744941_18
private theorem ok_6947577001_0 : scan19 6947577001 0 = true := by decide +kernel
private theorem ok_6947577001_3 : scan19 6947577001 3 = true := by decide +kernel
private theorem ok_6947577001_8 : scan19 6947577001 8 = true := by decide +kernel
private theorem ok_6947577001_10 : scan19 6947577001 10 = true := by decide +kernel
private theorem ok_6947577001_13 : scan19 6947577001 13 = true := by decide +kernel
private theorem ok_6947577001_17 : scan19 6947577001 17 = true := by decide +kernel
private theorem ok_6947577001_18 : scan19 6947577001 18 = true := by decide +kernel
private theorem ok_6947577001 : scan restMasks prefixMod 6947577001 = true := by
  apply scan_of_t19 6947577001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6947577001_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6947577001_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6947577001_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6947577001_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6947577001_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6947577001_17
  · exact ok_6947577001_18
private theorem ok_6948969301_0 : scan19 6948969301 0 = true := by decide +kernel
private theorem ok_6948969301_3 : scan19 6948969301 3 = true := by decide +kernel
private theorem ok_6948969301_7 : scan19 6948969301 7 = true := by decide +kernel
private theorem ok_6948969301_8 : scan19 6948969301 8 = true := by decide +kernel
private theorem ok_6948969301_9 : scan19 6948969301 9 = true := by decide +kernel
private theorem ok_6948969301_12 : scan19 6948969301 12 = true := by decide +kernel
private theorem ok_6948969301_17 : scan19 6948969301 17 = true := by decide +kernel
private theorem ok_6948969301 : scan restMasks prefixMod 6948969301 = true := by
  apply scan_of_t19 6948969301
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6948969301_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6948969301_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6948969301_7
  · exact ok_6948969301_8
  · exact ok_6948969301_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6948969301_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6948969301_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6960943081_2 : scan19 6960943081 2 = true := by decide +kernel
private theorem ok_6960943081_7 : scan19 6960943081 7 = true := by decide +kernel
private theorem ok_6960943081_9 : scan19 6960943081 9 = true := by decide +kernel
private theorem ok_6960943081_12 : scan19 6960943081 12 = true := by decide +kernel
private theorem ok_6960943081_16 : scan19 6960943081 16 = true := by decide +kernel
private theorem ok_6960943081_17 : scan19 6960943081 17 = true := by decide +kernel
private theorem ok_6960943081_18 : scan19 6960943081 18 = true := by decide +kernel
private theorem ok_6960943081 : scan restMasks prefixMod 6960943081 = true := by
  apply scan_of_t19 6960943081
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6960943081_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6960943081_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6960943081_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6960943081_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6960943081_16
  · exact ok_6960943081_17
  · exact ok_6960943081_18
private theorem ok_6973195321_0 : scan19 6973195321 0 = true := by decide +kernel
private theorem ok_6973195321_4 : scan19 6973195321 4 = true := by decide +kernel
private theorem ok_6973195321_5 : scan19 6973195321 5 = true := by decide +kernel
private theorem ok_6973195321_6 : scan19 6973195321 6 = true := by decide +kernel
private theorem ok_6973195321_9 : scan19 6973195321 9 = true := by decide +kernel
private theorem ok_6973195321_14 : scan19 6973195321 14 = true := by decide +kernel
private theorem ok_6973195321_16 : scan19 6973195321 16 = true := by decide +kernel
private theorem ok_6973195321 : scan restMasks prefixMod 6973195321 = true := by
  apply scan_of_t19 6973195321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6973195321_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6973195321_4
  · exact ok_6973195321_5
  · exact ok_6973195321_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6973195321_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6973195321_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6973195321_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6986561401_3 : scan19 6986561401 3 = true := by decide +kernel
private theorem ok_6986561401_4 : scan19 6986561401 4 = true := by decide +kernel
private theorem ok_6986561401_5 : scan19 6986561401 5 = true := by decide +kernel
private theorem ok_6986561401_8 : scan19 6986561401 8 = true := by decide +kernel
private theorem ok_6986561401_13 : scan19 6986561401 13 = true := by decide +kernel
private theorem ok_6986561401_15 : scan19 6986561401 15 = true := by decide +kernel
private theorem ok_6986561401_18 : scan19 6986561401 18 = true := by decide +kernel
private theorem ok_6986561401 : scan restMasks prefixMod 6986561401 = true := by
  apply scan_of_t19 6986561401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6986561401_3
  · exact ok_6986561401_4
  · exact ok_6986561401_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6986561401_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6986561401_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6986561401_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6986561401_18
private theorem ok_7018027381_1 : scan19 7018027381 1 = true := by decide +kernel
private theorem ok_7018027381_5 : scan19 7018027381 5 = true := by decide +kernel
private theorem ok_7018027381_6 : scan19 7018027381 6 = true := by decide +kernel
private theorem ok_7018027381_7 : scan19 7018027381 7 = true := by decide +kernel
private theorem ok_7018027381_10 : scan19 7018027381 10 = true := by decide +kernel
private theorem ok_7018027381_15 : scan19 7018027381 15 = true := by decide +kernel
private theorem ok_7018027381_17 : scan19 7018027381 17 = true := by decide +kernel
private theorem ok_7018027381 : scan restMasks prefixMod 7018027381 = true := by
  apply scan_of_t19 7018027381
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7018027381_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7018027381_5
  · exact ok_7018027381_6
  · exact ok_7018027381_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7018027381_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7018027381_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7018027381_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7019419681_0 : scan19 7019419681 0 = true := by decide +kernel
private theorem ok_7019419681_5 : scan19 7019419681 5 = true := by decide +kernel
private theorem ok_7019419681_7 : scan19 7019419681 7 = true := by decide +kernel
private theorem ok_7019419681_10 : scan19 7019419681 10 = true := by decide +kernel
private theorem ok_7019419681_14 : scan19 7019419681 14 = true := by decide +kernel
private theorem ok_7019419681_15 : scan19 7019419681 15 = true := by decide +kernel
private theorem ok_7019419681_16 : scan19 7019419681 16 = true := by decide +kernel
private theorem ok_7019419681 : scan restMasks prefixMod 7019419681 = true := by
  apply scan_of_t19 7019419681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7019419681_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7019419681_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7019419681_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7019419681_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7019419681_14
  · exact ok_7019419681_15
  · exact ok_7019419681_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7082073181_1 : scan19 7082073181 1 = true := by decide +kernel
private theorem ok_7082073181_2 : scan19 7082073181 2 = true := by decide +kernel
private theorem ok_7082073181_3 : scan19 7082073181 3 = true := by decide +kernel
private theorem ok_7082073181_6 : scan19 7082073181 6 = true := by decide +kernel
private theorem ok_7082073181_11 : scan19 7082073181 11 = true := by decide +kernel
private theorem ok_7082073181_13 : scan19 7082073181 13 = true := by decide +kernel
private theorem ok_7082073181_16 : scan19 7082073181 16 = true := by decide +kernel
private theorem ok_7082073181 : scan restMasks prefixMod 7082073181 = true := by
  apply scan_of_t19 7082073181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7082073181_1
  · exact ok_7082073181_2
  · exact ok_7082073181_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7082073181_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7082073181_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7082073181_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7082073181_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7088477761_3 : scan19 7088477761 3 = true := by decide +kernel
private theorem ok_7088477761_5 : scan19 7088477761 5 = true := by decide +kernel
private theorem ok_7088477761_8 : scan19 7088477761 8 = true := by decide +kernel
private theorem ok_7088477761_12 : scan19 7088477761 12 = true := by decide +kernel
private theorem ok_7088477761_13 : scan19 7088477761 13 = true := by decide +kernel
private theorem ok_7088477761_14 : scan19 7088477761 14 = true := by decide +kernel
private theorem ok_7088477761_17 : scan19 7088477761 17 = true := by decide +kernel
private theorem ok_7088477761 : scan restMasks prefixMod 7088477761 = true := by
  apply scan_of_t19 7088477761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7088477761_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7088477761_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7088477761_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7088477761_12
  · exact ok_7088477761_13
  · exact ok_7088477761_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7088477761_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7089034681_1 : scan19 7089034681 1 = true := by decide +kernel
private theorem ok_7089034681_4 : scan19 7089034681 4 = true := by decide +kernel
private theorem ok_7089034681_8 : scan19 7089034681 8 = true := by decide +kernel
private theorem ok_7089034681_9 : scan19 7089034681 9 = true := by decide +kernel
private theorem ok_7089034681_10 : scan19 7089034681 10 = true := by decide +kernel
private theorem ok_7089034681_13 : scan19 7089034681 13 = true := by decide +kernel
private theorem ok_7089034681_18 : scan19 7089034681 18 = true := by decide +kernel
private theorem ok_7089034681 : scan restMasks prefixMod 7089034681 = true := by
  apply scan_of_t19 7089034681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7089034681_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7089034681_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7089034681_8
  · exact ok_7089034681_9
  · exact ok_7089034681_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7089034681_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7089034681_18

def shardList17 : List ℕ := [6781614841,6814473121,6826446901,6830623801,6833686861,6849837541,6877126621,6878518921,6884923501,6894669601,6896897281,6897732661,6901074181,6902744941,6947577001,6948969301,6960943081,6973195321,6986561401,7018027381,7019419681,7082073181,7088477761,7089034681]
theorem shard17_ok : shardList17.all (scan restMasks prefixMod) = true := by
  simp only [shardList17, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_6781614841, ok_6814473121, ok_6826446901, ok_6830623801, ok_6833686861, ok_6849837541, ok_6877126621, ok_6878518921, ok_6884923501, ok_6894669601, ok_6896897281, ok_6897732661, ok_6901074181, ok_6902744941, ok_6947577001, ok_6948969301, ok_6960943081, ok_6973195321, ok_6986561401, ok_7018027381, ok_7019419681, ok_7082073181, ok_7088477761, ok_7089034681⟩

end SierpinskiBitmapRange19
