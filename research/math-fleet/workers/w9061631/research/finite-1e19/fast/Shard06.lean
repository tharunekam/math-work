import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard06 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_2443486501_1 : scan19 2443486501 1 = true := by decide +kernel
private theorem ok_2443486501_3 : scan19 2443486501 3 = true := by decide +kernel
private theorem ok_2443486501_6 : scan19 2443486501 6 = true := by decide +kernel
private theorem ok_2443486501_10 : scan19 2443486501 10 = true := by decide +kernel
private theorem ok_2443486501_11 : scan19 2443486501 11 = true := by decide +kernel
private theorem ok_2443486501_12 : scan19 2443486501 12 = true := by decide +kernel
private theorem ok_2443486501_15 : scan19 2443486501 15 = true := by decide +kernel
private theorem ok_2443486501 : scan restMasks prefixMod 2443486501 = true := by
  apply scan_of_t19 2443486501
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2443486501_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2443486501_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2443486501_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2443486501_10
  · exact ok_2443486501_11
  · exact ok_2443486501_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2443486501_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2464371001_3 : scan19 2464371001 3 = true := by decide +kernel
private theorem ok_2464371001_5 : scan19 2464371001 5 = true := by decide +kernel
private theorem ok_2464371001_8 : scan19 2464371001 8 = true := by decide +kernel
private theorem ok_2464371001_12 : scan19 2464371001 12 = true := by decide +kernel
private theorem ok_2464371001_13 : scan19 2464371001 13 = true := by decide +kernel
private theorem ok_2464371001_14 : scan19 2464371001 14 = true := by decide +kernel
private theorem ok_2464371001_17 : scan19 2464371001 17 = true := by decide +kernel
private theorem ok_2464371001 : scan restMasks prefixMod 2464371001 = true := by
  apply scan_of_t19 2464371001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2464371001_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2464371001_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2464371001_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2464371001_12
  · exact ok_2464371001_13
  · exact ok_2464371001_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2464371001_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2484141661_3 : scan19 2484141661 3 = true := by decide +kernel
private theorem ok_2484141661_4 : scan19 2484141661 4 = true := by decide +kernel
private theorem ok_2484141661_5 : scan19 2484141661 5 = true := by decide +kernel
private theorem ok_2484141661_8 : scan19 2484141661 8 = true := by decide +kernel
private theorem ok_2484141661_13 : scan19 2484141661 13 = true := by decide +kernel
private theorem ok_2484141661_15 : scan19 2484141661 15 = true := by decide +kernel
private theorem ok_2484141661_18 : scan19 2484141661 18 = true := by decide +kernel
private theorem ok_2484141661 : scan restMasks prefixMod 2484141661 = true := by
  apply scan_of_t19 2484141661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2484141661_3
  · exact ok_2484141661_4
  · exact ok_2484141661_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2484141661_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2484141661_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2484141661_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2484141661_18
private theorem ok_2491381621_1 : scan19 2491381621 1 = true := by decide +kernel
private theorem ok_2491381621_4 : scan19 2491381621 4 = true := by decide +kernel
private theorem ok_2491381621_8 : scan19 2491381621 8 = true := by decide +kernel
private theorem ok_2491381621_9 : scan19 2491381621 9 = true := by decide +kernel
private theorem ok_2491381621_10 : scan19 2491381621 10 = true := by decide +kernel
private theorem ok_2491381621_13 : scan19 2491381621 13 = true := by decide +kernel
private theorem ok_2491381621_18 : scan19 2491381621 18 = true := by decide +kernel
private theorem ok_2491381621 : scan restMasks prefixMod 2491381621 = true := by
  apply scan_of_t19 2491381621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2491381621_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2491381621_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2491381621_8
  · exact ok_2491381621_9
  · exact ok_2491381621_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2491381621_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2491381621_18
private theorem ok_2503355401_0 : scan19 2503355401 0 = true := by decide +kernel
private theorem ok_2503355401_3 : scan19 2503355401 3 = true := by decide +kernel
private theorem ok_2503355401_8 : scan19 2503355401 8 = true := by decide +kernel
private theorem ok_2503355401_10 : scan19 2503355401 10 = true := by decide +kernel
private theorem ok_2503355401_13 : scan19 2503355401 13 = true := by decide +kernel
private theorem ok_2503355401_17 : scan19 2503355401 17 = true := by decide +kernel
private theorem ok_2503355401_18 : scan19 2503355401 18 = true := by decide +kernel
private theorem ok_2503355401 : scan restMasks prefixMod 2503355401 = true := by
  apply scan_of_t19 2503355401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2503355401_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2503355401_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2503355401_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2503355401_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2503355401_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2503355401_17
  · exact ok_2503355401_18
private theorem ok_2536213681_0 : scan19 2536213681 0 = true := by decide +kernel
private theorem ok_2536213681_2 : scan19 2536213681 2 = true := by decide +kernel
private theorem ok_2536213681_5 : scan19 2536213681 5 = true := by decide +kernel
private theorem ok_2536213681_9 : scan19 2536213681 9 = true := by decide +kernel
private theorem ok_2536213681_10 : scan19 2536213681 10 = true := by decide +kernel
private theorem ok_2536213681_11 : scan19 2536213681 11 = true := by decide +kernel
private theorem ok_2536213681_14 : scan19 2536213681 14 = true := by decide +kernel
private theorem ok_2536213681 : scan restMasks prefixMod 2536213681 = true := by
  apply scan_of_t19 2536213681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2536213681_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2536213681_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2536213681_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2536213681_9
  · exact ok_2536213681_10
  · exact ok_2536213681_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2536213681_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2542618261_1 : scan19 2542618261 1 = true := by decide +kernel
private theorem ok_2542618261_2 : scan19 2542618261 2 = true := by decide +kernel
private theorem ok_2542618261_3 : scan19 2542618261 3 = true := by decide +kernel
private theorem ok_2542618261_6 : scan19 2542618261 6 = true := by decide +kernel
private theorem ok_2542618261_11 : scan19 2542618261 11 = true := by decide +kernel
private theorem ok_2542618261_13 : scan19 2542618261 13 = true := by decide +kernel
private theorem ok_2542618261_16 : scan19 2542618261 16 = true := by decide +kernel
private theorem ok_2542618261 : scan restMasks prefixMod 2542618261 = true := by
  apply scan_of_t19 2542618261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2542618261_1
  · exact ok_2542618261_2
  · exact ok_2542618261_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2542618261_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2542618261_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2542618261_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2542618261_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2554592041_1 : scan19 2554592041 1 = true := by decide +kernel
private theorem ok_2554592041_3 : scan19 2554592041 3 = true := by decide +kernel
private theorem ok_2554592041_6 : scan19 2554592041 6 = true := by decide +kernel
private theorem ok_2554592041_10 : scan19 2554592041 10 = true := by decide +kernel
private theorem ok_2554592041_11 : scan19 2554592041 11 = true := by decide +kernel
private theorem ok_2554592041_12 : scan19 2554592041 12 = true := by decide +kernel
private theorem ok_2554592041_15 : scan19 2554592041 15 = true := by decide +kernel
private theorem ok_2554592041 : scan restMasks prefixMod 2554592041 = true := by
  apply scan_of_t19 2554592041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2554592041_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2554592041_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2554592041_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2554592041_10
  · exact ok_2554592041_11
  · exact ok_2554592041_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2554592041_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2566844281_0 : scan19 2566844281 0 = true := by decide +kernel
private theorem ok_2566844281_3 : scan19 2566844281 3 = true := by decide +kernel
private theorem ok_2566844281_8 : scan19 2566844281 8 = true := by decide +kernel
private theorem ok_2566844281_10 : scan19 2566844281 10 = true := by decide +kernel
private theorem ok_2566844281_13 : scan19 2566844281 13 = true := by decide +kernel
private theorem ok_2566844281_17 : scan19 2566844281 17 = true := by decide +kernel
private theorem ok_2566844281_18 : scan19 2566844281 18 = true := by decide +kernel
private theorem ok_2566844281 : scan restMasks prefixMod 2566844281 = true := by
  apply scan_of_t19 2566844281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2566844281_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2566844281_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2566844281_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2566844281_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2566844281_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2566844281_17
  · exact ok_2566844281_18
private theorem ok_2577982681_4 : scan19 2577982681 4 = true := by decide +kernel
private theorem ok_2577982681_6 : scan19 2577982681 6 = true := by decide +kernel
private theorem ok_2577982681_9 : scan19 2577982681 9 = true := by decide +kernel
private theorem ok_2577982681_13 : scan19 2577982681 13 = true := by decide +kernel
private theorem ok_2577982681_14 : scan19 2577982681 14 = true := by decide +kernel
private theorem ok_2577982681_15 : scan19 2577982681 15 = true := by decide +kernel
private theorem ok_2577982681_18 : scan19 2577982681 18 = true := by decide +kernel
private theorem ok_2577982681 : scan restMasks prefixMod 2577982681 = true := by
  apply scan_of_t19 2577982681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2577982681_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2577982681_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2577982681_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2577982681_13
  · exact ok_2577982681_14
  · exact ok_2577982681_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2577982681_18
private theorem ok_2580210361_2 : scan19 2580210361 2 = true := by decide +kernel
private theorem ok_2580210361_7 : scan19 2580210361 7 = true := by decide +kernel
private theorem ok_2580210361_9 : scan19 2580210361 9 = true := by decide +kernel
private theorem ok_2580210361_12 : scan19 2580210361 12 = true := by decide +kernel
private theorem ok_2580210361_16 : scan19 2580210361 16 = true := by decide +kernel
private theorem ok_2580210361_17 : scan19 2580210361 17 = true := by decide +kernel
private theorem ok_2580210361_18 : scan19 2580210361 18 = true := by decide +kernel
private theorem ok_2580210361 : scan restMasks prefixMod 2580210361 = true := by
  apply scan_of_t19 2580210361
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2580210361_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2580210361_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2580210361_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2580210361_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2580210361_16
  · exact ok_2580210361_17
  · exact ok_2580210361_18
private theorem ok_2613068641_1 : scan19 2613068641 1 = true := by decide +kernel
private theorem ok_2613068641_4 : scan19 2613068641 4 = true := by decide +kernel
private theorem ok_2613068641_8 : scan19 2613068641 8 = true := by decide +kernel
private theorem ok_2613068641_9 : scan19 2613068641 9 = true := by decide +kernel
private theorem ok_2613068641_10 : scan19 2613068641 10 = true := by decide +kernel
private theorem ok_2613068641_13 : scan19 2613068641 13 = true := by decide +kernel
private theorem ok_2613068641_18 : scan19 2613068641 18 = true := by decide +kernel
private theorem ok_2613068641 : scan restMasks prefixMod 2613068641 = true := by
  apply scan_of_t19 2613068641
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2613068641_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2613068641_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2613068641_8
  · exact ok_2613068641_9
  · exact ok_2613068641_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2613068641_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2613068641_18
private theorem ok_2622814741_0 : scan19 2622814741 0 = true := by decide +kernel
private theorem ok_2622814741_5 : scan19 2622814741 5 = true := by decide +kernel
private theorem ok_2622814741_7 : scan19 2622814741 7 = true := by decide +kernel
private theorem ok_2622814741_10 : scan19 2622814741 10 = true := by decide +kernel
private theorem ok_2622814741_14 : scan19 2622814741 14 = true := by decide +kernel
private theorem ok_2622814741_15 : scan19 2622814741 15 = true := by decide +kernel
private theorem ok_2622814741_16 : scan19 2622814741 16 = true := by decide +kernel
private theorem ok_2622814741 : scan restMasks prefixMod 2622814741 = true := by
  apply scan_of_t19 2622814741
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2622814741_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2622814741_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2622814741_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2622814741_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2622814741_14
  · exact ok_2622814741_15
  · exact ok_2622814741_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2625042421_0 : scan19 2625042421 0 = true := by decide +kernel
private theorem ok_2625042421_3 : scan19 2625042421 3 = true := by decide +kernel
private theorem ok_2625042421_8 : scan19 2625042421 8 = true := by decide +kernel
private theorem ok_2625042421_10 : scan19 2625042421 10 = true := by decide +kernel
private theorem ok_2625042421_13 : scan19 2625042421 13 = true := by decide +kernel
private theorem ok_2625042421_17 : scan19 2625042421 17 = true := by decide +kernel
private theorem ok_2625042421_18 : scan19 2625042421 18 = true := by decide +kernel
private theorem ok_2625042421 : scan restMasks prefixMod 2625042421 = true := by
  apply scan_of_t19 2625042421
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2625042421_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625042421_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625042421_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625042421_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625042421_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625042421_17
  · exact ok_2625042421_18
private theorem ok_2625877801_2 : scan19 2625877801 2 = true := by decide +kernel
private theorem ok_2625877801_4 : scan19 2625877801 4 = true := by decide +kernel
private theorem ok_2625877801_7 : scan19 2625877801 7 = true := by decide +kernel
private theorem ok_2625877801_11 : scan19 2625877801 11 = true := by decide +kernel
private theorem ok_2625877801_12 : scan19 2625877801 12 = true := by decide +kernel
private theorem ok_2625877801_13 : scan19 2625877801 13 = true := by decide +kernel
private theorem ok_2625877801_16 : scan19 2625877801 16 = true := by decide +kernel
private theorem ok_2625877801 : scan restMasks prefixMod 2625877801 = true := by
  apply scan_of_t19 2625877801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625877801_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625877801_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625877801_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625877801_11
  · exact ok_2625877801_12
  · exact ok_2625877801_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2625877801_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2630890081_4 : scan19 2630890081 4 = true := by decide +kernel
private theorem ok_2630890081_6 : scan19 2630890081 6 = true := by decide +kernel
private theorem ok_2630890081_9 : scan19 2630890081 9 = true := by decide +kernel
private theorem ok_2630890081_13 : scan19 2630890081 13 = true := by decide +kernel
private theorem ok_2630890081_14 : scan19 2630890081 14 = true := by decide +kernel
private theorem ok_2630890081_15 : scan19 2630890081 15 = true := by decide +kernel
private theorem ok_2630890081_18 : scan19 2630890081 18 = true := by decide +kernel
private theorem ok_2630890081 : scan restMasks prefixMod 2630890081 = true := by
  apply scan_of_t19 2630890081
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2630890081_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2630890081_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2630890081_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2630890081_13
  · exact ok_2630890081_14
  · exact ok_2630890081_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2630890081_18
private theorem ok_2650660741_0 : scan19 2650660741 0 = true := by decide +kernel
private theorem ok_2650660741_4 : scan19 2650660741 4 = true := by decide +kernel
private theorem ok_2650660741_5 : scan19 2650660741 5 = true := by decide +kernel
private theorem ok_2650660741_6 : scan19 2650660741 6 = true := by decide +kernel
private theorem ok_2650660741_9 : scan19 2650660741 9 = true := by decide +kernel
private theorem ok_2650660741_14 : scan19 2650660741 14 = true := by decide +kernel
private theorem ok_2650660741_16 : scan19 2650660741 16 = true := by decide +kernel
private theorem ok_2650660741 : scan restMasks prefixMod 2650660741 = true := by
  apply scan_of_t19 2650660741
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2650660741_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2650660741_4
  · exact ok_2650660741_5
  · exact ok_2650660741_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2650660741_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2650660741_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2650660741_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2675722141_0 : scan19 2675722141 0 = true := by decide +kernel
private theorem ok_2675722141_5 : scan19 2675722141 5 = true := by decide +kernel
private theorem ok_2675722141_7 : scan19 2675722141 7 = true := by decide +kernel
private theorem ok_2675722141_10 : scan19 2675722141 10 = true := by decide +kernel
private theorem ok_2675722141_14 : scan19 2675722141 14 = true := by decide +kernel
private theorem ok_2675722141_15 : scan19 2675722141 15 = true := by decide +kernel
private theorem ok_2675722141_16 : scan19 2675722141 16 = true := by decide +kernel
private theorem ok_2675722141 : scan restMasks prefixMod 2675722141 = true := by
  apply scan_of_t19 2675722141
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2675722141_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2675722141_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2675722141_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2675722141_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2675722141_14
  · exact ok_2675722141_15
  · exact ok_2675722141_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2695492801_1 : scan19 2695492801 1 = true := by decide +kernel
private theorem ok_2695492801_5 : scan19 2695492801 5 = true := by decide +kernel
private theorem ok_2695492801_6 : scan19 2695492801 6 = true := by decide +kernel
private theorem ok_2695492801_7 : scan19 2695492801 7 = true := by decide +kernel
private theorem ok_2695492801_10 : scan19 2695492801 10 = true := by decide +kernel
private theorem ok_2695492801_15 : scan19 2695492801 15 = true := by decide +kernel
private theorem ok_2695492801_17 : scan19 2695492801 17 = true := by decide +kernel
private theorem ok_2695492801 : scan restMasks prefixMod 2695492801 = true := by
  apply scan_of_t19 2695492801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2695492801_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2695492801_5
  · exact ok_2695492801_6
  · exact ok_2695492801_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2695492801_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2695492801_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2695492801_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2714706541_0 : scan19 2714706541 0 = true := by decide +kernel
private theorem ok_2714706541_1 : scan19 2714706541 1 = true := by decide +kernel
private theorem ok_2714706541_2 : scan19 2714706541 2 = true := by decide +kernel
private theorem ok_2714706541_5 : scan19 2714706541 5 = true := by decide +kernel
private theorem ok_2714706541_10 : scan19 2714706541 10 = true := by decide +kernel
private theorem ok_2714706541_12 : scan19 2714706541 12 = true := by decide +kernel
private theorem ok_2714706541_15 : scan19 2714706541 15 = true := by decide +kernel
private theorem ok_2714706541 : scan restMasks prefixMod 2714706541 = true := by
  apply scan_of_t19 2714706541
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2714706541_0
  · exact ok_2714706541_1
  · exact ok_2714706541_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2714706541_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2714706541_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2714706541_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2714706541_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2746172521_2 : scan19 2746172521 2 = true := by decide +kernel
private theorem ok_2746172521_3 : scan19 2746172521 3 = true := by decide +kernel
private theorem ok_2746172521_4 : scan19 2746172521 4 = true := by decide +kernel
private theorem ok_2746172521_7 : scan19 2746172521 7 = true := by decide +kernel
private theorem ok_2746172521_12 : scan19 2746172521 12 = true := by decide +kernel
private theorem ok_2746172521_14 : scan19 2746172521 14 = true := by decide +kernel
private theorem ok_2746172521_17 : scan19 2746172521 17 = true := by decide +kernel
private theorem ok_2746172521 : scan restMasks prefixMod 2746172521 = true := by
  apply scan_of_t19 2746172521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2746172521_2
  · exact ok_2746172521_3
  · exact ok_2746172521_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2746172521_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2746172521_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2746172521_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2746172521_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2747564821_2 : scan19 2747564821 2 = true := by decide +kernel
private theorem ok_2747564821_4 : scan19 2747564821 4 = true := by decide +kernel
private theorem ok_2747564821_7 : scan19 2747564821 7 = true := by decide +kernel
private theorem ok_2747564821_11 : scan19 2747564821 11 = true := by decide +kernel
private theorem ok_2747564821_12 : scan19 2747564821 12 = true := by decide +kernel
private theorem ok_2747564821_13 : scan19 2747564821 13 = true := by decide +kernel
private theorem ok_2747564821_16 : scan19 2747564821 16 = true := by decide +kernel
private theorem ok_2747564821 : scan restMasks prefixMod 2747564821 = true := by
  apply scan_of_t19 2747564821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2747564821_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2747564821_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2747564821_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2747564821_11
  · exact ok_2747564821_12
  · exact ok_2747564821_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2747564821_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2763715501_0 : scan19 2763715501 0 = true := by decide +kernel
private theorem ok_2763715501_2 : scan19 2763715501 2 = true := by decide +kernel
private theorem ok_2763715501_5 : scan19 2763715501 5 = true := by decide +kernel
private theorem ok_2763715501_9 : scan19 2763715501 9 = true := by decide +kernel
private theorem ok_2763715501_10 : scan19 2763715501 10 = true := by decide +kernel
private theorem ok_2763715501_11 : scan19 2763715501 11 = true := by decide +kernel
private theorem ok_2763715501_14 : scan19 2763715501 14 = true := by decide +kernel
private theorem ok_2763715501 : scan restMasks prefixMod 2763715501 = true := by
  apply scan_of_t19 2763715501
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2763715501_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2763715501_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2763715501_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2763715501_9
  · exact ok_2763715501_10
  · exact ok_2763715501_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2763715501_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2765943181_3 : scan19 2765943181 3 = true := by decide +kernel
private theorem ok_2765943181_5 : scan19 2765943181 5 = true := by decide +kernel
private theorem ok_2765943181_8 : scan19 2765943181 8 = true := by decide +kernel
private theorem ok_2765943181_12 : scan19 2765943181 12 = true := by decide +kernel
private theorem ok_2765943181_13 : scan19 2765943181 13 = true := by decide +kernel
private theorem ok_2765943181_14 : scan19 2765943181 14 = true := by decide +kernel
private theorem ok_2765943181_17 : scan19 2765943181 17 = true := by decide +kernel
private theorem ok_2765943181 : scan restMasks prefixMod 2765943181 = true := by
  apply scan_of_t19 2765943181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2765943181_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2765943181_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2765943181_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2765943181_12
  · exact ok_2765943181_13
  · exact ok_2765943181_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2765943181_17
  · simp [scan19, fastBit, prefixMod]

def shardList06 : List ℕ := [2443486501,2464371001,2484141661,2491381621,2503355401,2536213681,2542618261,2554592041,2566844281,2577982681,2580210361,2613068641,2622814741,2625042421,2625877801,2630890081,2650660741,2675722141,2695492801,2714706541,2746172521,2747564821,2763715501,2765943181]
theorem shard06_ok : shardList06.all (scan restMasks prefixMod) = true := by
  simp only [shardList06, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_2443486501, ok_2464371001, ok_2484141661, ok_2491381621, ok_2503355401, ok_2536213681, ok_2542618261, ok_2554592041, ok_2566844281, ok_2577982681, ok_2580210361, ok_2613068641, ok_2622814741, ok_2625042421, ok_2625877801, ok_2630890081, ok_2650660741, ok_2675722141, ok_2695492801, ok_2714706541, ok_2746172521, ok_2747564821, ok_2763715501, ok_2765943181⟩

end SierpinskiBitmapRange19
