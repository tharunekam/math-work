import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard13 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_5116424041_2 : scan19 5116424041 2 = true := by decide +kernel
private theorem ok_5116424041_3 : scan19 5116424041 3 = true := by decide +kernel
private theorem ok_5116424041_4 : scan19 5116424041 4 = true := by decide +kernel
private theorem ok_5116424041_7 : scan19 5116424041 7 = true := by decide +kernel
private theorem ok_5116424041_12 : scan19 5116424041 12 = true := by decide +kernel
private theorem ok_5116424041_14 : scan19 5116424041 14 = true := by decide +kernel
private theorem ok_5116424041_17 : scan19 5116424041 17 = true := by decide +kernel
private theorem ok_5116424041 : scan restMasks prefixMod 5116424041 = true := by
  apply scan_of_t19 5116424041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5116424041_2
  · exact ok_5116424041_3
  · exact ok_5116424041_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5116424041_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5116424041_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5116424041_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5116424041_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5129233201_1 : scan19 5129233201 1 = true := by decide +kernel
private theorem ok_5129233201_5 : scan19 5129233201 5 = true := by decide +kernel
private theorem ok_5129233201_6 : scan19 5129233201 6 = true := by decide +kernel
private theorem ok_5129233201_7 : scan19 5129233201 7 = true := by decide +kernel
private theorem ok_5129233201_10 : scan19 5129233201 10 = true := by decide +kernel
private theorem ok_5129233201_15 : scan19 5129233201 15 = true := by decide +kernel
private theorem ok_5129233201_17 : scan19 5129233201 17 = true := by decide +kernel
private theorem ok_5129233201 : scan restMasks prefixMod 5129233201 = true := by
  apply scan_of_t19 5129233201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5129233201_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5129233201_5
  · exact ok_5129233201_6
  · exact ok_5129233201_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5129233201_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5129233201_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5129233201_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5160699181_0 : scan19 5160699181 0 = true := by decide +kernel
private theorem ok_5160699181_3 : scan19 5160699181 3 = true := by decide +kernel
private theorem ok_5160699181_7 : scan19 5160699181 7 = true := by decide +kernel
private theorem ok_5160699181_8 : scan19 5160699181 8 = true := by decide +kernel
private theorem ok_5160699181_9 : scan19 5160699181 9 = true := by decide +kernel
private theorem ok_5160699181_12 : scan19 5160699181 12 = true := by decide +kernel
private theorem ok_5160699181_17 : scan19 5160699181 17 = true := by decide +kernel
private theorem ok_5160699181 : scan restMasks prefixMod 5160699181 = true := by
  apply scan_of_t19 5160699181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5160699181_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5160699181_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5160699181_7
  · exact ok_5160699181_8
  · exact ok_5160699181_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5160699181_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5160699181_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5162091481_2 : scan19 5162091481 2 = true := by decide +kernel
private theorem ok_5162091481_7 : scan19 5162091481 7 = true := by decide +kernel
private theorem ok_5162091481_9 : scan19 5162091481 9 = true := by decide +kernel
private theorem ok_5162091481_12 : scan19 5162091481 12 = true := by decide +kernel
private theorem ok_5162091481_16 : scan19 5162091481 16 = true := by decide +kernel
private theorem ok_5162091481_17 : scan19 5162091481 17 = true := by decide +kernel
private theorem ok_5162091481_18 : scan19 5162091481 18 = true := by decide +kernel
private theorem ok_5162091481 : scan restMasks prefixMod 5162091481 = true := by
  apply scan_of_t19 5162091481
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5162091481_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5162091481_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5162091481_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5162091481_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5162091481_16
  · exact ok_5162091481_17
  · exact ok_5162091481_18
private theorem ok_5178242161_0 : scan19 5178242161 0 = true := by decide +kernel
private theorem ok_5178242161_5 : scan19 5178242161 5 = true := by decide +kernel
private theorem ok_5178242161_7 : scan19 5178242161 7 = true := by decide +kernel
private theorem ok_5178242161_10 : scan19 5178242161 10 = true := by decide +kernel
private theorem ok_5178242161_14 : scan19 5178242161 14 = true := by decide +kernel
private theorem ok_5178242161_15 : scan19 5178242161 15 = true := by decide +kernel
private theorem ok_5178242161_16 : scan19 5178242161 16 = true := by decide +kernel
private theorem ok_5178242161 : scan restMasks prefixMod 5178242161 = true := by
  apply scan_of_t19 5178242161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5178242161_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5178242161_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5178242161_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5178242161_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5178242161_14
  · exact ok_5178242161_15
  · exact ok_5178242161_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5181305221_2 : scan19 5181305221 2 = true := by decide +kernel
private theorem ok_5181305221_4 : scan19 5181305221 4 = true := by decide +kernel
private theorem ok_5181305221_7 : scan19 5181305221 7 = true := by decide +kernel
private theorem ok_5181305221_11 : scan19 5181305221 11 = true := by decide +kernel
private theorem ok_5181305221_12 : scan19 5181305221 12 = true := by decide +kernel
private theorem ok_5181305221_13 : scan19 5181305221 13 = true := by decide +kernel
private theorem ok_5181305221_16 : scan19 5181305221 16 = true := by decide +kernel
private theorem ok_5181305221 : scan restMasks prefixMod 5181305221 = true := by
  apply scan_of_t19 5181305221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5181305221_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5181305221_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5181305221_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5181305221_11
  · exact ok_5181305221_12
  · exact ok_5181305221_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5181305221_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5197455901_0 : scan19 5197455901 0 = true := by decide +kernel
private theorem ok_5197455901_2 : scan19 5197455901 2 = true := by decide +kernel
private theorem ok_5197455901_5 : scan19 5197455901 5 = true := by decide +kernel
private theorem ok_5197455901_9 : scan19 5197455901 9 = true := by decide +kernel
private theorem ok_5197455901_10 : scan19 5197455901 10 = true := by decide +kernel
private theorem ok_5197455901_11 : scan19 5197455901 11 = true := by decide +kernel
private theorem ok_5197455901_14 : scan19 5197455901 14 = true := by decide +kernel
private theorem ok_5197455901 : scan restMasks prefixMod 5197455901 = true := by
  apply scan_of_t19 5197455901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5197455901_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5197455901_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5197455901_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5197455901_9
  · exact ok_5197455901_10
  · exact ok_5197455901_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5197455901_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5224744981_3 : scan19 5224744981 3 = true := by decide +kernel
private theorem ok_5224744981_4 : scan19 5224744981 4 = true := by decide +kernel
private theorem ok_5224744981_5 : scan19 5224744981 5 = true := by decide +kernel
private theorem ok_5224744981_8 : scan19 5224744981 8 = true := by decide +kernel
private theorem ok_5224744981_13 : scan19 5224744981 13 = true := by decide +kernel
private theorem ok_5224744981_15 : scan19 5224744981 15 = true := by decide +kernel
private theorem ok_5224744981_18 : scan19 5224744981 18 = true := by decide +kernel
private theorem ok_5224744981 : scan restMasks prefixMod 5224744981 = true := by
  apply scan_of_t19 5224744981
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5224744981_3
  · exact ok_5224744981_4
  · exact ok_5224744981_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5224744981_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5224744981_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5224744981_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5224744981_18
private theorem ok_5226137281_3 : scan19 5226137281 3 = true := by decide +kernel
private theorem ok_5226137281_5 : scan19 5226137281 5 = true := by decide +kernel
private theorem ok_5226137281_8 : scan19 5226137281 8 = true := by decide +kernel
private theorem ok_5226137281_12 : scan19 5226137281 12 = true := by decide +kernel
private theorem ok_5226137281_13 : scan19 5226137281 13 = true := by decide +kernel
private theorem ok_5226137281_14 : scan19 5226137281 14 = true := by decide +kernel
private theorem ok_5226137281_17 : scan19 5226137281 17 = true := by decide +kernel
private theorem ok_5226137281 : scan restMasks prefixMod 5226137281 = true := by
  apply scan_of_t19 5226137281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5226137281_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5226137281_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5226137281_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5226137281_12
  · exact ok_5226137281_13
  · exact ok_5226137281_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5226137281_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5242287961_1 : scan19 5242287961 1 = true := by decide +kernel
private theorem ok_5242287961_3 : scan19 5242287961 3 = true := by decide +kernel
private theorem ok_5242287961_6 : scan19 5242287961 6 = true := by decide +kernel
private theorem ok_5242287961_10 : scan19 5242287961 10 = true := by decide +kernel
private theorem ok_5242287961_11 : scan19 5242287961 11 = true := by decide +kernel
private theorem ok_5242287961_12 : scan19 5242287961 12 = true := by decide +kernel
private theorem ok_5242287961_15 : scan19 5242287961 15 = true := by decide +kernel
private theorem ok_5242287961 : scan restMasks prefixMod 5242287961 = true := by
  apply scan_of_t19 5242287961
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5242287961_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5242287961_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5242287961_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5242287961_10
  · exact ok_5242287961_11
  · exact ok_5242287961_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5242287961_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5250363301_0 : scan19 5250363301 0 = true := by decide +kernel
private theorem ok_5250363301_2 : scan19 5250363301 2 = true := by decide +kernel
private theorem ok_5250363301_5 : scan19 5250363301 5 = true := by decide +kernel
private theorem ok_5250363301_9 : scan19 5250363301 9 = true := by decide +kernel
private theorem ok_5250363301_10 : scan19 5250363301 10 = true := by decide +kernel
private theorem ok_5250363301_11 : scan19 5250363301 11 = true := by decide +kernel
private theorem ok_5250363301_14 : scan19 5250363301 14 = true := by decide +kernel
private theorem ok_5250363301 : scan restMasks prefixMod 5250363301 = true := by
  apply scan_of_t19 5250363301
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5250363301_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5250363301_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5250363301_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5250363301_9
  · exact ok_5250363301_10
  · exact ok_5250363301_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5250363301_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5302156861_0 : scan19 5302156861 0 = true := by decide +kernel
private theorem ok_5302156861_3 : scan19 5302156861 3 = true := by decide +kernel
private theorem ok_5302156861_8 : scan19 5302156861 8 = true := by decide +kernel
private theorem ok_5302156861_10 : scan19 5302156861 10 = true := by decide +kernel
private theorem ok_5302156861_13 : scan19 5302156861 13 = true := by decide +kernel
private theorem ok_5302156861_17 : scan19 5302156861 17 = true := by decide +kernel
private theorem ok_5302156861_18 : scan19 5302156861 18 = true := by decide +kernel
private theorem ok_5302156861 : scan restMasks prefixMod 5302156861 = true := by
  apply scan_of_t19 5302156861
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5302156861_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5302156861_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5302156861_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5302156861_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5302156861_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5302156861_17
  · exact ok_5302156861_18
private theorem ok_5322205981_2 : scan19 5322205981 2 = true := by decide +kernel
private theorem ok_5322205981_6 : scan19 5322205981 6 = true := by decide +kernel
private theorem ok_5322205981_7 : scan19 5322205981 7 = true := by decide +kernel
private theorem ok_5322205981_8 : scan19 5322205981 8 = true := by decide +kernel
private theorem ok_5322205981_11 : scan19 5322205981 11 = true := by decide +kernel
private theorem ok_5322205981_16 : scan19 5322205981 16 = true := by decide +kernel
private theorem ok_5322205981_18 : scan19 5322205981 18 = true := by decide +kernel
private theorem ok_5322205981 : scan restMasks prefixMod 5322205981 = true := by
  apply scan_of_t19 5322205981
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5322205981_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5322205981_6
  · exact ok_5322205981_7
  · exact ok_5322205981_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5322205981_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5322205981_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5322205981_18
private theorem ok_5344761241_1 : scan19 5344761241 1 = true := by decide +kernel
private theorem ok_5344761241_6 : scan19 5344761241 6 = true := by decide +kernel
private theorem ok_5344761241_8 : scan19 5344761241 8 = true := by decide +kernel
private theorem ok_5344761241_11 : scan19 5344761241 11 = true := by decide +kernel
private theorem ok_5344761241_15 : scan19 5344761241 15 = true := by decide +kernel
private theorem ok_5344761241_16 : scan19 5344761241 16 = true := by decide +kernel
private theorem ok_5344761241_17 : scan19 5344761241 17 = true := by decide +kernel
private theorem ok_5344761241 : scan restMasks prefixMod 5344761241 = true := by
  apply scan_of_t19 5344761241
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5344761241_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5344761241_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5344761241_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5344761241_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5344761241_15
  · exact ok_5344761241_16
  · exact ok_5344761241_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5352836581_0 : scan19 5352836581 0 = true := by decide +kernel
private theorem ok_5352836581_5 : scan19 5352836581 5 = true := by decide +kernel
private theorem ok_5352836581_7 : scan19 5352836581 7 = true := by decide +kernel
private theorem ok_5352836581_10 : scan19 5352836581 10 = true := by decide +kernel
private theorem ok_5352836581_14 : scan19 5352836581 14 = true := by decide +kernel
private theorem ok_5352836581_15 : scan19 5352836581 15 = true := by decide +kernel
private theorem ok_5352836581_16 : scan19 5352836581 16 = true := by decide +kernel
private theorem ok_5352836581 : scan restMasks prefixMod 5352836581 = true := by
  apply scan_of_t19 5352836581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5352836581_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5352836581_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5352836581_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5352836581_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5352836581_14
  · exact ok_5352836581_15
  · exact ok_5352836581_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5367038041_0 : scan19 5367038041 0 = true := by decide +kernel
private theorem ok_5367038041_3 : scan19 5367038041 3 = true := by decide +kernel
private theorem ok_5367038041_7 : scan19 5367038041 7 = true := by decide +kernel
private theorem ok_5367038041_8 : scan19 5367038041 8 = true := by decide +kernel
private theorem ok_5367038041_9 : scan19 5367038041 9 = true := by decide +kernel
private theorem ok_5367038041_12 : scan19 5367038041 12 = true := by decide +kernel
private theorem ok_5367038041_17 : scan19 5367038041 17 = true := by decide +kernel
private theorem ok_5367038041 : scan restMasks prefixMod 5367038041 = true := by
  apply scan_of_t19 5367038041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5367038041_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5367038041_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5367038041_7
  · exact ok_5367038041_8
  · exact ok_5367038041_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5367038041_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5367038041_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5392656361_4 : scan19 5392656361 4 = true := by decide +kernel
private theorem ok_5392656361_6 : scan19 5392656361 6 = true := by decide +kernel
private theorem ok_5392656361_9 : scan19 5392656361 9 = true := by decide +kernel
private theorem ok_5392656361_13 : scan19 5392656361 13 = true := by decide +kernel
private theorem ok_5392656361_14 : scan19 5392656361 14 = true := by decide +kernel
private theorem ok_5392656361_15 : scan19 5392656361 15 = true := by decide +kernel
private theorem ok_5392656361_18 : scan19 5392656361 18 = true := by decide +kernel
private theorem ok_5392656361 : scan restMasks prefixMod 5392656361 = true := by
  apply scan_of_t19 5392656361
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5392656361_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5392656361_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5392656361_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5392656361_13
  · exact ok_5392656361_14
  · exact ok_5392656361_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5392656361_18
private theorem ok_5408807041_2 : scan19 5408807041 2 = true := by decide +kernel
private theorem ok_5408807041_4 : scan19 5408807041 4 = true := by decide +kernel
private theorem ok_5408807041_7 : scan19 5408807041 7 = true := by decide +kernel
private theorem ok_5408807041_11 : scan19 5408807041 11 = true := by decide +kernel
private theorem ok_5408807041_12 : scan19 5408807041 12 = true := by decide +kernel
private theorem ok_5408807041_13 : scan19 5408807041 13 = true := by decide +kernel
private theorem ok_5408807041_16 : scan19 5408807041 16 = true := by decide +kernel
private theorem ok_5408807041 : scan restMasks prefixMod 5408807041 = true := by
  apply scan_of_t19 5408807041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5408807041_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5408807041_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5408807041_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5408807041_11
  · exact ok_5408807041_12
  · exact ok_5408807041_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5408807041_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5436096121_1 : scan19 5436096121 1 = true := by decide +kernel
private theorem ok_5436096121_5 : scan19 5436096121 5 = true := by decide +kernel
private theorem ok_5436096121_6 : scan19 5436096121 6 = true := by decide +kernel
private theorem ok_5436096121_7 : scan19 5436096121 7 = true := by decide +kernel
private theorem ok_5436096121_10 : scan19 5436096121 10 = true := by decide +kernel
private theorem ok_5436096121_15 : scan19 5436096121 15 = true := by decide +kernel
private theorem ok_5436096121_17 : scan19 5436096121 17 = true := by decide +kernel
private theorem ok_5436096121 : scan restMasks prefixMod 5436096121 = true := by
  apply scan_of_t19 5436096121
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436096121_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436096121_5
  · exact ok_5436096121_6
  · exact ok_5436096121_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436096121_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436096121_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436096121_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5436653041_1 : scan19 5436653041 1 = true := by decide +kernel
private theorem ok_5436653041_2 : scan19 5436653041 2 = true := by decide +kernel
private theorem ok_5436653041_3 : scan19 5436653041 3 = true := by decide +kernel
private theorem ok_5436653041_6 : scan19 5436653041 6 = true := by decide +kernel
private theorem ok_5436653041_11 : scan19 5436653041 11 = true := by decide +kernel
private theorem ok_5436653041_13 : scan19 5436653041 13 = true := by decide +kernel
private theorem ok_5436653041_16 : scan19 5436653041 16 = true := by decide +kernel
private theorem ok_5436653041 : scan restMasks prefixMod 5436653041 = true := by
  apply scan_of_t19 5436653041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436653041_1
  · exact ok_5436653041_2
  · exact ok_5436653041_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436653041_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436653041_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436653041_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5436653041_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5437488421_0 : scan19 5437488421 0 = true := by decide +kernel
private theorem ok_5437488421_5 : scan19 5437488421 5 = true := by decide +kernel
private theorem ok_5437488421_7 : scan19 5437488421 7 = true := by decide +kernel
private theorem ok_5437488421_10 : scan19 5437488421 10 = true := by decide +kernel
private theorem ok_5437488421_14 : scan19 5437488421 14 = true := by decide +kernel
private theorem ok_5437488421_15 : scan19 5437488421 15 = true := by decide +kernel
private theorem ok_5437488421_16 : scan19 5437488421 16 = true := by decide +kernel
private theorem ok_5437488421 : scan restMasks prefixMod 5437488421 = true := by
  apply scan_of_t19 5437488421
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5437488421_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5437488421_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5437488421_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5437488421_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5437488421_14
  · exact ok_5437488421_15
  · exact ok_5437488421_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5453639101_3 : scan19 5453639101 3 = true := by decide +kernel
private theorem ok_5453639101_5 : scan19 5453639101 5 = true := by decide +kernel
private theorem ok_5453639101_8 : scan19 5453639101 8 = true := by decide +kernel
private theorem ok_5453639101_12 : scan19 5453639101 12 = true := by decide +kernel
private theorem ok_5453639101_13 : scan19 5453639101 13 = true := by decide +kernel
private theorem ok_5453639101_14 : scan19 5453639101 14 = true := by decide +kernel
private theorem ok_5453639101_17 : scan19 5453639101 17 = true := by decide +kernel
private theorem ok_5453639101 : scan restMasks prefixMod 5453639101 = true := by
  apply scan_of_t19 5453639101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5453639101_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5453639101_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5453639101_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5453639101_12
  · exact ok_5453639101_13
  · exact ok_5453639101_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5453639101_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5507938801_2 : scan19 5507938801 2 = true := by decide +kernel
private theorem ok_5507938801_3 : scan19 5507938801 3 = true := by decide +kernel
private theorem ok_5507938801_4 : scan19 5507938801 4 = true := by decide +kernel
private theorem ok_5507938801_7 : scan19 5507938801 7 = true := by decide +kernel
private theorem ok_5507938801_12 : scan19 5507938801 12 = true := by decide +kernel
private theorem ok_5507938801_14 : scan19 5507938801 14 = true := by decide +kernel
private theorem ok_5507938801_17 : scan19 5507938801 17 = true := by decide +kernel
private theorem ok_5507938801 : scan restMasks prefixMod 5507938801 = true := by
  apply scan_of_t19 5507938801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5507938801_2
  · exact ok_5507938801_3
  · exact ok_5507938801_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5507938801_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5507938801_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5507938801_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5507938801_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5524089481_0 : scan19 5524089481 0 = true := by decide +kernel
private theorem ok_5524089481_1 : scan19 5524089481 1 = true := by decide +kernel
private theorem ok_5524089481_2 : scan19 5524089481 2 = true := by decide +kernel
private theorem ok_5524089481_5 : scan19 5524089481 5 = true := by decide +kernel
private theorem ok_5524089481_10 : scan19 5524089481 10 = true := by decide +kernel
private theorem ok_5524089481_12 : scan19 5524089481 12 = true := by decide +kernel
private theorem ok_5524089481_15 : scan19 5524089481 15 = true := by decide +kernel
private theorem ok_5524089481 : scan restMasks prefixMod 5524089481 = true := by
  apply scan_of_t19 5524089481
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5524089481_0
  · exact ok_5524089481_1
  · exact ok_5524089481_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5524089481_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5524089481_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5524089481_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5524089481_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]

def shardList13 : List ℕ := [5116424041,5129233201,5160699181,5162091481,5178242161,5181305221,5197455901,5224744981,5226137281,5242287961,5250363301,5302156861,5322205981,5344761241,5352836581,5367038041,5392656361,5408807041,5436096121,5436653041,5437488421,5453639101,5507938801,5524089481]
theorem shard13_ok : shardList13.all (scan restMasks prefixMod) = true := by
  simp only [shardList13, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_5116424041, ok_5129233201, ok_5160699181, ok_5162091481, ok_5178242161, ok_5181305221, ok_5197455901, ok_5224744981, ok_5226137281, ok_5242287961, ok_5250363301, ok_5302156861, ok_5322205981, ok_5344761241, ok_5352836581, ok_5367038041, ok_5392656361, ok_5408807041, ok_5436096121, ok_5436653041, ok_5437488421, ok_5453639101, ok_5507938801, ok_5524089481⟩

end SierpinskiBitmapRange19
