import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard08 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_3163862521_0 : scan19 3163862521 0 = true := by decide +kernel
private theorem ok_3163862521_4 : scan19 3163862521 4 = true := by decide +kernel
private theorem ok_3163862521_5 : scan19 3163862521 5 = true := by decide +kernel
private theorem ok_3163862521_6 : scan19 3163862521 6 = true := by decide +kernel
private theorem ok_3163862521_9 : scan19 3163862521 9 = true := by decide +kernel
private theorem ok_3163862521_14 : scan19 3163862521 14 = true := by decide +kernel
private theorem ok_3163862521_16 : scan19 3163862521 16 = true := by decide +kernel
private theorem ok_3163862521 : scan restMasks prefixMod 3163862521 = true := by
  apply scan_of_t19 3163862521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3163862521_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3163862521_4
  · exact ok_3163862521_5
  · exact ok_3163862521_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3163862521_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3163862521_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3163862521_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3173608621_1 : scan19 3173608621 1 = true := by decide +kernel
private theorem ok_3173608621_3 : scan19 3173608621 3 = true := by decide +kernel
private theorem ok_3173608621_6 : scan19 3173608621 6 = true := by decide +kernel
private theorem ok_3173608621_10 : scan19 3173608621 10 = true := by decide +kernel
private theorem ok_3173608621_11 : scan19 3173608621 11 = true := by decide +kernel
private theorem ok_3173608621_12 : scan19 3173608621 12 = true := by decide +kernel
private theorem ok_3173608621_15 : scan19 3173608621 15 = true := by decide +kernel
private theorem ok_3173608621 : scan restMasks prefixMod 3173608621 = true := by
  apply scan_of_t19 3173608621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3173608621_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3173608621_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3173608621_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3173608621_10
  · exact ok_3173608621_11
  · exact ok_3173608621_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3173608621_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3181683961_0 : scan19 3181683961 0 = true := by decide +kernel
private theorem ok_3181683961_2 : scan19 3181683961 2 = true := by decide +kernel
private theorem ok_3181683961_5 : scan19 3181683961 5 = true := by decide +kernel
private theorem ok_3181683961_9 : scan19 3181683961 9 = true := by decide +kernel
private theorem ok_3181683961_10 : scan19 3181683961 10 = true := by decide +kernel
private theorem ok_3181683961_11 : scan19 3181683961 11 = true := by decide +kernel
private theorem ok_3181683961_14 : scan19 3181683961 14 = true := by decide +kernel
private theorem ok_3181683961 : scan restMasks prefixMod 3181683961 = true := by
  apply scan_of_t19 3181683961
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3181683961_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3181683961_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3181683961_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3181683961_9
  · exact ok_3181683961_10
  · exact ok_3181683961_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3181683961_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3186417781_4 : scan19 3186417781 4 = true := by decide +kernel
private theorem ok_3186417781_6 : scan19 3186417781 6 = true := by decide +kernel
private theorem ok_3186417781_9 : scan19 3186417781 9 = true := by decide +kernel
private theorem ok_3186417781_13 : scan19 3186417781 13 = true := by decide +kernel
private theorem ok_3186417781_14 : scan19 3186417781 14 = true := by decide +kernel
private theorem ok_3186417781_15 : scan19 3186417781 15 = true := by decide +kernel
private theorem ok_3186417781_18 : scan19 3186417781 18 = true := by decide +kernel
private theorem ok_3186417781 : scan restMasks prefixMod 3186417781 = true := by
  apply scan_of_t19 3186417781
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3186417781_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3186417781_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3186417781_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3186417781_13
  · exact ok_3186417781_14
  · exact ok_3186417781_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3186417781_18
private theorem ok_3188645461_2 : scan19 3188645461 2 = true := by decide +kernel
private theorem ok_3188645461_7 : scan19 3188645461 7 = true := by decide +kernel
private theorem ok_3188645461_9 : scan19 3188645461 9 = true := by decide +kernel
private theorem ok_3188645461_12 : scan19 3188645461 12 = true := by decide +kernel
private theorem ok_3188645461_16 : scan19 3188645461 16 = true := by decide +kernel
private theorem ok_3188645461_17 : scan19 3188645461 17 = true := by decide +kernel
private theorem ok_3188645461_18 : scan19 3188645461 18 = true := by decide +kernel
private theorem ok_3188645461 : scan restMasks prefixMod 3188645461 = true := by
  apply scan_of_t19 3188645461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3188645461_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3188645461_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3188645461_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3188645461_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3188645461_16
  · exact ok_3188645461_17
  · exact ok_3188645461_18
private theorem ok_3232920601_2 : scan19 3232920601 2 = true := by decide +kernel
private theorem ok_3232920601_3 : scan19 3232920601 3 = true := by decide +kernel
private theorem ok_3232920601_4 : scan19 3232920601 4 = true := by decide +kernel
private theorem ok_3232920601_7 : scan19 3232920601 7 = true := by decide +kernel
private theorem ok_3232920601_12 : scan19 3232920601 12 = true := by decide +kernel
private theorem ok_3232920601_14 : scan19 3232920601 14 = true := by decide +kernel
private theorem ok_3232920601_17 : scan19 3232920601 17 = true := by decide +kernel
private theorem ok_3232920601 : scan restMasks prefixMod 3232920601 = true := by
  apply scan_of_t19 3232920601
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3232920601_2
  · exact ok_3232920601_3
  · exact ok_3232920601_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3232920601_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3232920601_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3232920601_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3232920601_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3234312901_2 : scan19 3234312901 2 = true := by decide +kernel
private theorem ok_3234312901_4 : scan19 3234312901 4 = true := by decide +kernel
private theorem ok_3234312901_7 : scan19 3234312901 7 = true := by decide +kernel
private theorem ok_3234312901_11 : scan19 3234312901 11 = true := by decide +kernel
private theorem ok_3234312901_12 : scan19 3234312901 12 = true := by decide +kernel
private theorem ok_3234312901_13 : scan19 3234312901 13 = true := by decide +kernel
private theorem ok_3234312901_16 : scan19 3234312901 16 = true := by decide +kernel
private theorem ok_3234312901 : scan restMasks prefixMod 3234312901 = true := by
  apply scan_of_t19 3234312901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3234312901_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3234312901_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3234312901_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3234312901_11
  · exact ok_3234312901_12
  · exact ok_3234312901_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3234312901_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3246286681_1 : scan19 3246286681 1 = true := by decide +kernel
private theorem ok_3246286681_2 : scan19 3246286681 2 = true := by decide +kernel
private theorem ok_3246286681_3 : scan19 3246286681 3 = true := by decide +kernel
private theorem ok_3246286681_6 : scan19 3246286681 6 = true := by decide +kernel
private theorem ok_3246286681_11 : scan19 3246286681 11 = true := by decide +kernel
private theorem ok_3246286681_13 : scan19 3246286681 13 = true := by decide +kernel
private theorem ok_3246286681_16 : scan19 3246286681 16 = true := by decide +kernel
private theorem ok_3246286681 : scan restMasks prefixMod 3246286681 = true := by
  apply scan_of_t19 3246286681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3246286681_1
  · exact ok_3246286681_2
  · exact ok_3246286681_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3246286681_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3246286681_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3246286681_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3246286681_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3250463581_0 : scan19 3250463581 0 = true := by decide +kernel
private theorem ok_3250463581_2 : scan19 3250463581 2 = true := by decide +kernel
private theorem ok_3250463581_5 : scan19 3250463581 5 = true := by decide +kernel
private theorem ok_3250463581_9 : scan19 3250463581 9 = true := by decide +kernel
private theorem ok_3250463581_10 : scan19 3250463581 10 = true := by decide +kernel
private theorem ok_3250463581_11 : scan19 3250463581 11 = true := by decide +kernel
private theorem ok_3250463581_14 : scan19 3250463581 14 = true := by decide +kernel
private theorem ok_3250463581 : scan restMasks prefixMod 3250463581 = true := by
  apply scan_of_t19 3250463581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3250463581_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3250463581_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3250463581_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3250463581_9
  · exact ok_3250463581_10
  · exact ok_3250463581_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3250463581_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3304763281_0 : scan19 3304763281 0 = true := by decide +kernel
private theorem ok_3304763281_1 : scan19 3304763281 1 = true := by decide +kernel
private theorem ok_3304763281_4 : scan19 3304763281 4 = true := by decide +kernel
private theorem ok_3304763281_9 : scan19 3304763281 9 = true := by decide +kernel
private theorem ok_3304763281_11 : scan19 3304763281 11 = true := by decide +kernel
private theorem ok_3304763281_14 : scan19 3304763281 14 = true := by decide +kernel
private theorem ok_3304763281_18 : scan19 3304763281 18 = true := by decide +kernel
private theorem ok_3304763281 : scan restMasks prefixMod 3304763281 = true := by
  apply scan_of_t19 3304763281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3304763281_0
  · exact ok_3304763281_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3304763281_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3304763281_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3304763281_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3304763281_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3304763281_18
private theorem ok_3320913961_2 : scan19 3320913961 2 = true := by decide +kernel
private theorem ok_3320913961_7 : scan19 3320913961 7 = true := by decide +kernel
private theorem ok_3320913961_9 : scan19 3320913961 9 = true := by decide +kernel
private theorem ok_3320913961_12 : scan19 3320913961 12 = true := by decide +kernel
private theorem ok_3320913961_16 : scan19 3320913961 16 = true := by decide +kernel
private theorem ok_3320913961_17 : scan19 3320913961 17 = true := by decide +kernel
private theorem ok_3320913961_18 : scan19 3320913961 18 = true := by decide +kernel
private theorem ok_3320913961 : scan restMasks prefixMod 3320913961 = true := by
  apply scan_of_t19 3320913961
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3320913961_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3320913961_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3320913961_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3320913961_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3320913961_16
  · exact ok_3320913961_17
  · exact ok_3320913961_18
private theorem ok_3367416781_1 : scan19 3367416781 1 = true := by decide +kernel
private theorem ok_3367416781_5 : scan19 3367416781 5 = true := by decide +kernel
private theorem ok_3367416781_6 : scan19 3367416781 6 = true := by decide +kernel
private theorem ok_3367416781_7 : scan19 3367416781 7 = true := by decide +kernel
private theorem ok_3367416781_10 : scan19 3367416781 10 = true := by decide +kernel
private theorem ok_3367416781_15 : scan19 3367416781 15 = true := by decide +kernel
private theorem ok_3367416781_17 : scan19 3367416781 17 = true := by decide +kernel
private theorem ok_3367416781 : scan restMasks prefixMod 3367416781 = true := by
  apply scan_of_t19 3367416781
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3367416781_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3367416781_5
  · exact ok_3367416781_6
  · exact ok_3367416781_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3367416781_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3367416781_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3367416781_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3368809081_0 : scan19 3368809081 0 = true := by decide +kernel
private theorem ok_3368809081_5 : scan19 3368809081 5 = true := by decide +kernel
private theorem ok_3368809081_7 : scan19 3368809081 7 = true := by decide +kernel
private theorem ok_3368809081_10 : scan19 3368809081 10 = true := by decide +kernel
private theorem ok_3368809081_14 : scan19 3368809081 14 = true := by decide +kernel
private theorem ok_3368809081_15 : scan19 3368809081 15 = true := by decide +kernel
private theorem ok_3368809081_16 : scan19 3368809081 16 = true := by decide +kernel
private theorem ok_3368809081 : scan restMasks prefixMod 3368809081 = true := by
  apply scan_of_t19 3368809081
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3368809081_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3368809081_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3368809081_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3368809081_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3368809081_14
  · exact ok_3368809081_15
  · exact ok_3368809081_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3374378281_3 : scan19 3374378281 3 = true := by decide +kernel
private theorem ok_3374378281_5 : scan19 3374378281 5 = true := by decide +kernel
private theorem ok_3374378281_8 : scan19 3374378281 8 = true := by decide +kernel
private theorem ok_3374378281_12 : scan19 3374378281 12 = true := by decide +kernel
private theorem ok_3374378281_13 : scan19 3374378281 13 = true := by decide +kernel
private theorem ok_3374378281_14 : scan19 3374378281 14 = true := by decide +kernel
private theorem ok_3374378281_17 : scan19 3374378281 17 = true := by decide +kernel
private theorem ok_3374378281 : scan restMasks prefixMod 3374378281 = true := by
  apply scan_of_t19 3374378281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3374378281_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3374378281_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3374378281_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3374378281_12
  · exact ok_3374378281_13
  · exact ok_3374378281_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3374378281_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3380225941_1 : scan19 3380225941 1 = true := by decide +kernel
private theorem ok_3380225941_4 : scan19 3380225941 4 = true := by decide +kernel
private theorem ok_3380225941_8 : scan19 3380225941 8 = true := by decide +kernel
private theorem ok_3380225941_9 : scan19 3380225941 9 = true := by decide +kernel
private theorem ok_3380225941_10 : scan19 3380225941 10 = true := by decide +kernel
private theorem ok_3380225941_13 : scan19 3380225941 13 = true := by decide +kernel
private theorem ok_3380225941_18 : scan19 3380225941 18 = true := by decide +kernel
private theorem ok_3380225941 : scan restMasks prefixMod 3380225941 = true := by
  apply scan_of_t19 3380225941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3380225941_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3380225941_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3380225941_8
  · exact ok_3380225941_9
  · exact ok_3380225941_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3380225941_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3380225941_18
private theorem ok_3393035101_2 : scan19 3393035101 2 = true := by decide +kernel
private theorem ok_3393035101_4 : scan19 3393035101 4 = true := by decide +kernel
private theorem ok_3393035101_7 : scan19 3393035101 7 = true := by decide +kernel
private theorem ok_3393035101_11 : scan19 3393035101 11 = true := by decide +kernel
private theorem ok_3393035101_12 : scan19 3393035101 12 = true := by decide +kernel
private theorem ok_3393035101_13 : scan19 3393035101 13 = true := by decide +kernel
private theorem ok_3393035101_16 : scan19 3393035101 16 = true := by decide +kernel
private theorem ok_3393035101 : scan restMasks prefixMod 3393035101 = true := by
  apply scan_of_t19 3393035101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3393035101_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3393035101_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3393035101_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3393035101_11
  · exact ok_3393035101_12
  · exact ok_3393035101_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3393035101_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3394427401_1 : scan19 3394427401 1 = true := by decide +kernel
private theorem ok_3394427401_2 : scan19 3394427401 2 = true := by decide +kernel
private theorem ok_3394427401_3 : scan19 3394427401 3 = true := by decide +kernel
private theorem ok_3394427401_6 : scan19 3394427401 6 = true := by decide +kernel
private theorem ok_3394427401_11 : scan19 3394427401 11 = true := by decide +kernel
private theorem ok_3394427401_13 : scan19 3394427401 13 = true := by decide +kernel
private theorem ok_3394427401_16 : scan19 3394427401 16 = true := by decide +kernel
private theorem ok_3394427401 : scan restMasks prefixMod 3394427401 = true := by
  apply scan_of_t19 3394427401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3394427401_1
  · exact ok_3394427401_2
  · exact ok_3394427401_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3394427401_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3394427401_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3394427401_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3394427401_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3464877781_1 : scan19 3464877781 1 = true := by decide +kernel
private theorem ok_3464877781_4 : scan19 3464877781 4 = true := by decide +kernel
private theorem ok_3464877781_8 : scan19 3464877781 8 = true := by decide +kernel
private theorem ok_3464877781_9 : scan19 3464877781 9 = true := by decide +kernel
private theorem ok_3464877781_10 : scan19 3464877781 10 = true := by decide +kernel
private theorem ok_3464877781_13 : scan19 3464877781 13 = true := by decide +kernel
private theorem ok_3464877781_18 : scan19 3464877781 18 = true := by decide +kernel
private theorem ok_3464877781 : scan restMasks prefixMod 3464877781 = true := by
  apply scan_of_t19 3464877781
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3464877781_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3464877781_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3464877781_8
  · exact ok_3464877781_9
  · exact ok_3464877781_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3464877781_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3464877781_18
private theorem ok_3481028461_2 : scan19 3481028461 2 = true := by decide +kernel
private theorem ok_3481028461_6 : scan19 3481028461 6 = true := by decide +kernel
private theorem ok_3481028461_7 : scan19 3481028461 7 = true := by decide +kernel
private theorem ok_3481028461_8 : scan19 3481028461 8 = true := by decide +kernel
private theorem ok_3481028461_11 : scan19 3481028461 11 = true := by decide +kernel
private theorem ok_3481028461_16 : scan19 3481028461 16 = true := by decide +kernel
private theorem ok_3481028461_18 : scan19 3481028461 18 = true := by decide +kernel
private theorem ok_3481028461 : scan restMasks prefixMod 3481028461 = true := by
  apply scan_of_t19 3481028461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3481028461_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3481028461_6
  · exact ok_3481028461_7
  · exact ok_3481028461_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3481028461_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3481028461_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3481028461_18
private theorem ok_3508874461_1 : scan19 3508874461 1 = true := by decide +kernel
private theorem ok_3508874461_6 : scan19 3508874461 6 = true := by decide +kernel
private theorem ok_3508874461_8 : scan19 3508874461 8 = true := by decide +kernel
private theorem ok_3508874461_11 : scan19 3508874461 11 = true := by decide +kernel
private theorem ok_3508874461_15 : scan19 3508874461 15 = true := by decide +kernel
private theorem ok_3508874461_16 : scan19 3508874461 16 = true := by decide +kernel
private theorem ok_3508874461_17 : scan19 3508874461 17 = true := by decide +kernel
private theorem ok_3508874461 : scan restMasks prefixMod 3508874461 = true := by
  apply scan_of_t19 3508874461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3508874461_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3508874461_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3508874461_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3508874461_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3508874461_15
  · exact ok_3508874461_16
  · exact ok_3508874461_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3509709841_0 : scan19 3509709841 0 = true := by decide +kernel
private theorem ok_3509709841_2 : scan19 3509709841 2 = true := by decide +kernel
private theorem ok_3509709841_5 : scan19 3509709841 5 = true := by decide +kernel
private theorem ok_3509709841_9 : scan19 3509709841 9 = true := by decide +kernel
private theorem ok_3509709841_10 : scan19 3509709841 10 = true := by decide +kernel
private theorem ok_3509709841_11 : scan19 3509709841 11 = true := by decide +kernel
private theorem ok_3509709841_14 : scan19 3509709841 14 = true := by decide +kernel
private theorem ok_3509709841 : scan restMasks prefixMod 3509709841 = true := by
  apply scan_of_t19 3509709841
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3509709841_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3509709841_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3509709841_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3509709841_9
  · exact ok_3509709841_10
  · exact ok_3509709841_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3509709841_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3525860521_0 : scan19 3525860521 0 = true := by decide +kernel
private theorem ok_3525860521_3 : scan19 3525860521 3 = true := by decide +kernel
private theorem ok_3525860521_7 : scan19 3525860521 7 = true := by decide +kernel
private theorem ok_3525860521_8 : scan19 3525860521 8 = true := by decide +kernel
private theorem ok_3525860521_9 : scan19 3525860521 9 = true := by decide +kernel
private theorem ok_3525860521_12 : scan19 3525860521 12 = true := by decide +kernel
private theorem ok_3525860521_17 : scan19 3525860521 17 = true := by decide +kernel
private theorem ok_3525860521 : scan restMasks prefixMod 3525860521 = true := by
  apply scan_of_t19 3525860521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3525860521_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3525860521_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3525860521_7
  · exact ok_3525860521_8
  · exact ok_3525860521_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3525860521_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3525860521_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3528923581_0 : scan19 3528923581 0 = true := by decide +kernel
private theorem ok_3528923581_4 : scan19 3528923581 4 = true := by decide +kernel
private theorem ok_3528923581_5 : scan19 3528923581 5 = true := by decide +kernel
private theorem ok_3528923581_6 : scan19 3528923581 6 = true := by decide +kernel
private theorem ok_3528923581_9 : scan19 3528923581 9 = true := by decide +kernel
private theorem ok_3528923581_14 : scan19 3528923581 14 = true := by decide +kernel
private theorem ok_3528923581_16 : scan19 3528923581 16 = true := by decide +kernel
private theorem ok_3528923581 : scan restMasks prefixMod 3528923581 = true := by
  apply scan_of_t19 3528923581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3528923581_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3528923581_4
  · exact ok_3528923581_5
  · exact ok_3528923581_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3528923581_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3528923581_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3528923581_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3545074261_2 : scan19 3545074261 2 = true := by decide +kernel
private theorem ok_3545074261_3 : scan19 3545074261 3 = true := by decide +kernel
private theorem ok_3545074261_4 : scan19 3545074261 4 = true := by decide +kernel
private theorem ok_3545074261_7 : scan19 3545074261 7 = true := by decide +kernel
private theorem ok_3545074261_12 : scan19 3545074261 12 = true := by decide +kernel
private theorem ok_3545074261_14 : scan19 3545074261 14 = true := by decide +kernel
private theorem ok_3545074261_17 : scan19 3545074261 17 = true := by decide +kernel
private theorem ok_3545074261 : scan restMasks prefixMod 3545074261 = true := by
  apply scan_of_t19 3545074261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3545074261_2
  · exact ok_3545074261_3
  · exact ok_3545074261_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3545074261_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3545074261_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3545074261_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3545074261_17
  · simp [scan19, fastBit, prefixMod]

def shardList08 : List ℕ := [3163862521,3173608621,3181683961,3186417781,3188645461,3232920601,3234312901,3246286681,3250463581,3304763281,3320913961,3367416781,3368809081,3374378281,3380225941,3393035101,3394427401,3464877781,3481028461,3508874461,3509709841,3525860521,3528923581,3545074261]
theorem shard08_ok : shardList08.all (scan restMasks prefixMod) = true := by
  simp only [shardList08, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_3163862521, ok_3173608621, ok_3181683961, ok_3186417781, ok_3188645461, ok_3232920601, ok_3234312901, ok_3246286681, ok_3250463581, ok_3304763281, ok_3320913961, ok_3367416781, ok_3368809081, ok_3374378281, ok_3380225941, ok_3393035101, ok_3394427401, ok_3464877781, ok_3481028461, ok_3508874461, ok_3509709841, ok_3525860521, ok_3528923581, ok_3545074261⟩

end SierpinskiBitmapRange19
