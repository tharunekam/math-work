import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard01 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_395691661_3 : scan19 395691661 3 = true := by decide +kernel
private theorem ok_395691661_5 : scan19 395691661 5 = true := by decide +kernel
private theorem ok_395691661_8 : scan19 395691661 8 = true := by decide +kernel
private theorem ok_395691661_12 : scan19 395691661 12 = true := by decide +kernel
private theorem ok_395691661_13 : scan19 395691661 13 = true := by decide +kernel
private theorem ok_395691661_14 : scan19 395691661 14 = true := by decide +kernel
private theorem ok_395691661_17 : scan19 395691661 17 = true := by decide +kernel
private theorem ok_395691661 : scan restMasks prefixMod 395691661 = true := by
  apply scan_of_t19 395691661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_395691661_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_395691661_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_395691661_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_395691661_12
  · exact ok_395691661_13
  · exact ok_395691661_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_395691661_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_408500821_1 : scan19 408500821 1 = true := by decide +kernel
private theorem ok_408500821_6 : scan19 408500821 6 = true := by decide +kernel
private theorem ok_408500821_8 : scan19 408500821 8 = true := by decide +kernel
private theorem ok_408500821_11 : scan19 408500821 11 = true := by decide +kernel
private theorem ok_408500821_15 : scan19 408500821 15 = true := by decide +kernel
private theorem ok_408500821_16 : scan19 408500821 16 = true := by decide +kernel
private theorem ok_408500821_17 : scan19 408500821 17 = true := by decide +kernel
private theorem ok_408500821 : scan restMasks prefixMod 408500821 = true := by
  apply scan_of_t19 408500821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_408500821_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_408500821_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_408500821_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_408500821_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_408500821_15
  · exact ok_408500821_16
  · exact ok_408500821_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_421866901_0 : scan19 421866901 0 = true := by decide +kernel
private theorem ok_421866901_5 : scan19 421866901 5 = true := by decide +kernel
private theorem ok_421866901_7 : scan19 421866901 7 = true := by decide +kernel
private theorem ok_421866901_10 : scan19 421866901 10 = true := by decide +kernel
private theorem ok_421866901_14 : scan19 421866901 14 = true := by decide +kernel
private theorem ok_421866901_15 : scan19 421866901 15 = true := by decide +kernel
private theorem ok_421866901_16 : scan19 421866901 16 = true := by decide +kernel
private theorem ok_421866901 : scan restMasks prefixMod 421866901 = true := by
  apply scan_of_t19 421866901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_421866901_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_421866901_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_421866901_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_421866901_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_421866901_14
  · exact ok_421866901_15
  · exact ok_421866901_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_422702281_1 : scan19 422702281 1 = true := by decide +kernel
private theorem ok_422702281_4 : scan19 422702281 4 = true := by decide +kernel
private theorem ok_422702281_8 : scan19 422702281 8 = true := by decide +kernel
private theorem ok_422702281_9 : scan19 422702281 9 = true := by decide +kernel
private theorem ok_422702281_10 : scan19 422702281 10 = true := by decide +kernel
private theorem ok_422702281_13 : scan19 422702281 13 = true := by decide +kernel
private theorem ok_422702281_18 : scan19 422702281 18 = true := by decide +kernel
private theorem ok_422702281 : scan restMasks prefixMod 422702281 = true := by
  apply scan_of_t19 422702281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_422702281_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_422702281_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_422702281_8
  · exact ok_422702281_9
  · exact ok_422702281_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_422702281_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_422702281_18
private theorem ok_472546621_2 : scan19 472546621 2 = true := by decide +kernel
private theorem ok_472546621_4 : scan19 472546621 4 = true := by decide +kernel
private theorem ok_472546621_7 : scan19 472546621 7 = true := by decide +kernel
private theorem ok_472546621_11 : scan19 472546621 11 = true := by decide +kernel
private theorem ok_472546621_12 : scan19 472546621 12 = true := by decide +kernel
private theorem ok_472546621_13 : scan19 472546621 13 = true := by decide +kernel
private theorem ok_472546621_16 : scan19 472546621 16 = true := by decide +kernel
private theorem ok_472546621 : scan restMasks prefixMod 472546621 = true := by
  apply scan_of_t19 472546621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_472546621_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_472546621_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_472546621_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_472546621_11
  · exact ok_472546621_12
  · exact ok_472546621_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_472546621_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_499557241_0 : scan19 499557241 0 = true := by decide +kernel
private theorem ok_499557241_3 : scan19 499557241 3 = true := by decide +kernel
private theorem ok_499557241_7 : scan19 499557241 7 = true := by decide +kernel
private theorem ok_499557241_8 : scan19 499557241 8 = true := by decide +kernel
private theorem ok_499557241_9 : scan19 499557241 9 = true := by decide +kernel
private theorem ok_499557241_12 : scan19 499557241 12 = true := by decide +kernel
private theorem ok_499557241_17 : scan19 499557241 17 = true := by decide +kernel
private theorem ok_499557241 : scan restMasks prefixMod 499557241 = true := by
  apply scan_of_t19 499557241
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_499557241_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_499557241_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_499557241_7
  · exact ok_499557241_8
  · exact ok_499557241_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_499557241_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_499557241_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_511531021_2 : scan19 511531021 2 = true := by decide +kernel
private theorem ok_511531021_7 : scan19 511531021 7 = true := by decide +kernel
private theorem ok_511531021_9 : scan19 511531021 9 = true := by decide +kernel
private theorem ok_511531021_12 : scan19 511531021 12 = true := by decide +kernel
private theorem ok_511531021_16 : scan19 511531021 16 = true := by decide +kernel
private theorem ok_511531021_17 : scan19 511531021 17 = true := by decide +kernel
private theorem ok_511531021_18 : scan19 511531021 18 = true := by decide +kernel
private theorem ok_511531021 : scan restMasks prefixMod 511531021 = true := by
  apply scan_of_t19 511531021
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_511531021_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_511531021_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_511531021_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_511531021_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_511531021_16
  · exact ok_511531021_17
  · exact ok_511531021_18
private theorem ok_515707921_1 : scan19 515707921 1 = true := by decide +kernel
private theorem ok_515707921_5 : scan19 515707921 5 = true := by decide +kernel
private theorem ok_515707921_6 : scan19 515707921 6 = true := by decide +kernel
private theorem ok_515707921_7 : scan19 515707921 7 = true := by decide +kernel
private theorem ok_515707921_10 : scan19 515707921 10 = true := by decide +kernel
private theorem ok_515707921_15 : scan19 515707921 15 = true := by decide +kernel
private theorem ok_515707921_17 : scan19 515707921 17 = true := by decide +kernel
private theorem ok_515707921 : scan restMasks prefixMod 515707921 = true := by
  apply scan_of_t19 515707921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_515707921_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_515707921_5
  · exact ok_515707921_6
  · exact ok_515707921_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_515707921_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_515707921_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_515707921_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_542997001_0 : scan19 542997001 0 = true := by decide +kernel
private theorem ok_542997001_1 : scan19 542997001 1 = true := by decide +kernel
private theorem ok_542997001_4 : scan19 542997001 4 = true := by decide +kernel
private theorem ok_542997001_9 : scan19 542997001 9 = true := by decide +kernel
private theorem ok_542997001_11 : scan19 542997001 11 = true := by decide +kernel
private theorem ok_542997001_14 : scan19 542997001 14 = true := by decide +kernel
private theorem ok_542997001_18 : scan19 542997001 18 = true := by decide +kernel
private theorem ok_542997001 : scan restMasks prefixMod 542997001 = true := by
  apply scan_of_t19 542997001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_542997001_0
  · exact ok_542997001_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_542997001_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_542997001_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_542997001_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_542997001_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_542997001_18
private theorem ok_563603041_3 : scan19 563603041 3 = true := by decide +kernel
private theorem ok_563603041_4 : scan19 563603041 4 = true := by decide +kernel
private theorem ok_563603041_5 : scan19 563603041 5 = true := by decide +kernel
private theorem ok_563603041_8 : scan19 563603041 8 = true := by decide +kernel
private theorem ok_563603041_13 : scan19 563603041 13 = true := by decide +kernel
private theorem ok_563603041_15 : scan19 563603041 15 = true := by decide +kernel
private theorem ok_563603041_18 : scan19 563603041 18 = true := by decide +kernel
private theorem ok_563603041 : scan restMasks prefixMod 563603041 = true := by
  apply scan_of_t19 563603041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_563603041_3
  · exact ok_563603041_4
  · exact ok_563603041_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_563603041_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_563603041_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_563603041_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_563603041_18
private theorem ok_608435101_0 : scan19 608435101 0 = true := by decide +kernel
private theorem ok_608435101_4 : scan19 608435101 4 = true := by decide +kernel
private theorem ok_608435101_5 : scan19 608435101 5 = true := by decide +kernel
private theorem ok_608435101_6 : scan19 608435101 6 = true := by decide +kernel
private theorem ok_608435101_9 : scan19 608435101 9 = true := by decide +kernel
private theorem ok_608435101_14 : scan19 608435101 14 = true := by decide +kernel
private theorem ok_608435101_16 : scan19 608435101 16 = true := by decide +kernel
private theorem ok_608435101 : scan restMasks prefixMod 608435101 = true := by
  apply scan_of_t19 608435101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_608435101_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_608435101_4
  · exact ok_608435101_5
  · exact ok_608435101_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_608435101_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_608435101_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_608435101_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_626813461_1 : scan19 626813461 1 = true := by decide +kernel
private theorem ok_626813461_5 : scan19 626813461 5 = true := by decide +kernel
private theorem ok_626813461_6 : scan19 626813461 6 = true := by decide +kernel
private theorem ok_626813461_7 : scan19 626813461 7 = true := by decide +kernel
private theorem ok_626813461_10 : scan19 626813461 10 = true := by decide +kernel
private theorem ok_626813461_15 : scan19 626813461 15 = true := by decide +kernel
private theorem ok_626813461_17 : scan19 626813461 17 = true := by decide +kernel
private theorem ok_626813461 : scan restMasks prefixMod 626813461 = true := by
  apply scan_of_t19 626813461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_626813461_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_626813461_5
  · exact ok_626813461_6
  · exact ok_626813461_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_626813461_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_626813461_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_626813461_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_650204101_1 : scan19 650204101 1 = true := by decide +kernel
private theorem ok_650204101_4 : scan19 650204101 4 = true := by decide +kernel
private theorem ok_650204101_8 : scan19 650204101 8 = true := by decide +kernel
private theorem ok_650204101_9 : scan19 650204101 9 = true := by decide +kernel
private theorem ok_650204101_10 : scan19 650204101 10 = true := by decide +kernel
private theorem ok_650204101_13 : scan19 650204101 13 = true := by decide +kernel
private theorem ok_650204101_18 : scan19 650204101 18 = true := by decide +kernel
private theorem ok_650204101 : scan restMasks prefixMod 650204101 = true := by
  apply scan_of_t19 650204101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_650204101_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_650204101_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_650204101_8
  · exact ok_650204101_9
  · exact ok_650204101_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_650204101_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_650204101_18
private theorem ok_652431781_2 : scan19 652431781 2 = true := by decide +kernel
private theorem ok_652431781_4 : scan19 652431781 4 = true := by decide +kernel
private theorem ok_652431781_7 : scan19 652431781 7 = true := by decide +kernel
private theorem ok_652431781_11 : scan19 652431781 11 = true := by decide +kernel
private theorem ok_652431781_12 : scan19 652431781 12 = true := by decide +kernel
private theorem ok_652431781_13 : scan19 652431781 13 = true := by decide +kernel
private theorem ok_652431781_16 : scan19 652431781 16 = true := by decide +kernel
private theorem ok_652431781 : scan restMasks prefixMod 652431781 = true := by
  apply scan_of_t19 652431781
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_652431781_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_652431781_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_652431781_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_652431781_11
  · exact ok_652431781_12
  · exact ok_652431781_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_652431781_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_685290061_3 : scan19 685290061 3 = true := by decide +kernel
private theorem ok_685290061_4 : scan19 685290061 4 = true := by decide +kernel
private theorem ok_685290061_5 : scan19 685290061 5 = true := by decide +kernel
private theorem ok_685290061_8 : scan19 685290061 8 = true := by decide +kernel
private theorem ok_685290061_13 : scan19 685290061 13 = true := by decide +kernel
private theorem ok_685290061_15 : scan19 685290061 15 = true := by decide +kernel
private theorem ok_685290061_18 : scan19 685290061 18 = true := by decide +kernel
private theorem ok_685290061 : scan restMasks prefixMod 685290061 = true := by
  apply scan_of_t19 685290061
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_685290061_3
  · exact ok_685290061_4
  · exact ok_685290061_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_685290061_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_685290061_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_685290061_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_685290061_18
private theorem ok_695036161_0 : scan19 695036161 0 = true := by decide +kernel
private theorem ok_695036161_2 : scan19 695036161 2 = true := by decide +kernel
private theorem ok_695036161_5 : scan19 695036161 5 = true := by decide +kernel
private theorem ok_695036161_9 : scan19 695036161 9 = true := by decide +kernel
private theorem ok_695036161_10 : scan19 695036161 10 = true := by decide +kernel
private theorem ok_695036161_11 : scan19 695036161 11 = true := by decide +kernel
private theorem ok_695036161_14 : scan19 695036161 14 = true := by decide +kernel
private theorem ok_695036161 : scan restMasks prefixMod 695036161 = true := by
  apply scan_of_t19 695036161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_695036161_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_695036161_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_695036161_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_695036161_9
  · exact ok_695036161_10
  · exact ok_695036161_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_695036161_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_697263841_3 : scan19 697263841 3 = true := by decide +kernel
private theorem ok_697263841_5 : scan19 697263841 5 = true := by decide +kernel
private theorem ok_697263841_8 : scan19 697263841 8 = true := by decide +kernel
private theorem ok_697263841_12 : scan19 697263841 12 = true := by decide +kernel
private theorem ok_697263841_13 : scan19 697263841 13 = true := by decide +kernel
private theorem ok_697263841_14 : scan19 697263841 14 = true := by decide +kernel
private theorem ok_697263841_17 : scan19 697263841 17 = true := by decide +kernel
private theorem ok_697263841 : scan restMasks prefixMod 697263841 = true := by
  apply scan_of_t19 697263841
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_697263841_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_697263841_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_697263841_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_697263841_12
  · exact ok_697263841_13
  · exact ok_697263841_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_697263841_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_703111501_1 : scan19 703111501 1 = true := by decide +kernel
private theorem ok_703111501_4 : scan19 703111501 4 = true := by decide +kernel
private theorem ok_703111501_8 : scan19 703111501 8 = true := by decide +kernel
private theorem ok_703111501_9 : scan19 703111501 9 = true := by decide +kernel
private theorem ok_703111501_10 : scan19 703111501 10 = true := by decide +kernel
private theorem ok_703111501_13 : scan19 703111501 13 = true := by decide +kernel
private theorem ok_703111501_18 : scan19 703111501 18 = true := by decide +kernel
private theorem ok_703111501 : scan restMasks prefixMod 703111501 = true := by
  apply scan_of_t19 703111501
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_703111501_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_703111501_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_703111501_8
  · exact ok_703111501_9
  · exact ok_703111501_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_703111501_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_703111501_18
private theorem ok_722882161_0 : scan19 722882161 0 = true := by decide +kernel
private theorem ok_722882161_1 : scan19 722882161 1 = true := by decide +kernel
private theorem ok_722882161_4 : scan19 722882161 4 = true := by decide +kernel
private theorem ok_722882161_9 : scan19 722882161 9 = true := by decide +kernel
private theorem ok_722882161_11 : scan19 722882161 11 = true := by decide +kernel
private theorem ok_722882161_14 : scan19 722882161 14 = true := by decide +kernel
private theorem ok_722882161_18 : scan19 722882161 18 = true := by decide +kernel
private theorem ok_722882161 : scan restMasks prefixMod 722882161 = true := by
  apply scan_of_t19 722882161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_722882161_0
  · exact ok_722882161_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_722882161_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_722882161_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_722882161_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_722882161_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_722882161_18
private theorem ok_742931281_0 : scan19 742931281 0 = true := by decide +kernel
private theorem ok_742931281_3 : scan19 742931281 3 = true := by decide +kernel
private theorem ok_742931281_7 : scan19 742931281 7 = true := by decide +kernel
private theorem ok_742931281_8 : scan19 742931281 8 = true := by decide +kernel
private theorem ok_742931281_9 : scan19 742931281 9 = true := by decide +kernel
private theorem ok_742931281_12 : scan19 742931281 12 = true := by decide +kernel
private theorem ok_742931281_17 : scan19 742931281 17 = true := by decide +kernel
private theorem ok_742931281 : scan restMasks prefixMod 742931281 = true := by
  apply scan_of_t19 742931281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_742931281_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_742931281_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_742931281_7
  · exact ok_742931281_8
  · exact ok_742931281_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_742931281_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_742931281_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_747943561_0 : scan19 747943561 0 = true := by decide +kernel
private theorem ok_747943561_2 : scan19 747943561 2 = true := by decide +kernel
private theorem ok_747943561_5 : scan19 747943561 5 = true := by decide +kernel
private theorem ok_747943561_9 : scan19 747943561 9 = true := by decide +kernel
private theorem ok_747943561_10 : scan19 747943561 10 = true := by decide +kernel
private theorem ok_747943561_11 : scan19 747943561 11 = true := by decide +kernel
private theorem ok_747943561_14 : scan19 747943561 14 = true := by decide +kernel
private theorem ok_747943561 : scan restMasks prefixMod 747943561 = true := by
  apply scan_of_t19 747943561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_747943561_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_747943561_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_747943561_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_747943561_9
  · exact ok_747943561_10
  · exact ok_747943561_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_747943561_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_755740441_1 : scan19 755740441 1 = true := by decide +kernel
private theorem ok_755740441_3 : scan19 755740441 3 = true := by decide +kernel
private theorem ok_755740441_6 : scan19 755740441 6 = true := by decide +kernel
private theorem ok_755740441_10 : scan19 755740441 10 = true := by decide +kernel
private theorem ok_755740441_11 : scan19 755740441 11 = true := by decide +kernel
private theorem ok_755740441_12 : scan19 755740441 12 = true := by decide +kernel
private theorem ok_755740441_15 : scan19 755740441 15 = true := by decide +kernel
private theorem ok_755740441 : scan restMasks prefixMod 755740441 = true := by
  apply scan_of_t19 755740441
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_755740441_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_755740441_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_755740441_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_755740441_10
  · exact ok_755740441_11
  · exact ok_755740441_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_755740441_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_767157301_0 : scan19 767157301 0 = true := by decide +kernel
private theorem ok_767157301_4 : scan19 767157301 4 = true := by decide +kernel
private theorem ok_767157301_5 : scan19 767157301 5 = true := by decide +kernel
private theorem ok_767157301_6 : scan19 767157301 6 = true := by decide +kernel
private theorem ok_767157301_9 : scan19 767157301 9 = true := by decide +kernel
private theorem ok_767157301_14 : scan19 767157301 14 = true := by decide +kernel
private theorem ok_767157301_16 : scan19 767157301 16 = true := by decide +kernel
private theorem ok_767157301 : scan restMasks prefixMod 767157301 = true := by
  apply scan_of_t19 767157301
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_767157301_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_767157301_4
  · exact ok_767157301_5
  · exact ok_767157301_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_767157301_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_767157301_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_767157301_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_767714221_0 : scan19 767714221 0 = true := by decide +kernel
private theorem ok_767714221_1 : scan19 767714221 1 = true := by decide +kernel
private theorem ok_767714221_2 : scan19 767714221 2 = true := by decide +kernel
private theorem ok_767714221_5 : scan19 767714221 5 = true := by decide +kernel
private theorem ok_767714221_10 : scan19 767714221 10 = true := by decide +kernel
private theorem ok_767714221_12 : scan19 767714221 12 = true := by decide +kernel
private theorem ok_767714221_15 : scan19 767714221 15 = true := by decide +kernel
private theorem ok_767714221 : scan restMasks prefixMod 767714221 = true := by
  apply scan_of_t19 767714221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_767714221_0
  · exact ok_767714221_1
  · exact ok_767714221_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_767714221_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_767714221_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_767714221_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_767714221_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]

def shardList01 : List ℕ := [395691661,408500821,421866901,422702281,472546621,499557241,511531021,515707921,542997001,563603041,608435101,626813461,650204101,652431781,685290061,695036161,697263841,703111501,722882161,742931281,747943561,755740441,767157301,767714221]
theorem shard01_ok : shardList01.all (scan restMasks prefixMod) = true := by
  simp only [shardList01, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_395691661, ok_408500821, ok_421866901, ok_422702281, ok_472546621, ok_499557241, ok_511531021, ok_515707921, ok_542997001, ok_563603041, ok_608435101, ok_626813461, ok_650204101, ok_652431781, ok_685290061, ok_695036161, ok_697263841, ok_703111501, ok_722882161, ok_742931281, ok_747943561, ok_755740441, ok_767157301, ok_767714221⟩

end SierpinskiBitmapRange19
