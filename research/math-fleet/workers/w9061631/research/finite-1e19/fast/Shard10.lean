import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard10 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_3975851881_1 : scan19 3975851881 1 = true := by decide +kernel
private theorem ok_3975851881_5 : scan19 3975851881 5 = true := by decide +kernel
private theorem ok_3975851881_6 : scan19 3975851881 6 = true := by decide +kernel
private theorem ok_3975851881_7 : scan19 3975851881 7 = true := by decide +kernel
private theorem ok_3975851881_10 : scan19 3975851881 10 = true := by decide +kernel
private theorem ok_3975851881_15 : scan19 3975851881 15 = true := by decide +kernel
private theorem ok_3975851881_17 : scan19 3975851881 17 = true := by decide +kernel
private theorem ok_3975851881 : scan restMasks prefixMod 3975851881 = true := by
  apply scan_of_t19 3975851881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3975851881_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3975851881_5
  · exact ok_3975851881_6
  · exact ok_3975851881_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3975851881_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3975851881_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3975851881_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4002027121_0 : scan19 4002027121 0 = true := by decide +kernel
private theorem ok_4002027121_3 : scan19 4002027121 3 = true := by decide +kernel
private theorem ok_4002027121_7 : scan19 4002027121 7 = true := by decide +kernel
private theorem ok_4002027121_8 : scan19 4002027121 8 = true := by decide +kernel
private theorem ok_4002027121_9 : scan19 4002027121 9 = true := by decide +kernel
private theorem ok_4002027121_12 : scan19 4002027121 12 = true := by decide +kernel
private theorem ok_4002027121_17 : scan19 4002027121 17 = true := by decide +kernel
private theorem ok_4002027121 : scan restMasks prefixMod 4002027121 = true := by
  apply scan_of_t19 4002027121
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4002027121_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4002027121_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4002027121_7
  · exact ok_4002027121_8
  · exact ok_4002027121_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4002027121_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4002027121_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4014836281_1 : scan19 4014836281 1 = true := by decide +kernel
private theorem ok_4014836281_3 : scan19 4014836281 3 = true := by decide +kernel
private theorem ok_4014836281_6 : scan19 4014836281 6 = true := by decide +kernel
private theorem ok_4014836281_10 : scan19 4014836281 10 = true := by decide +kernel
private theorem ok_4014836281_11 : scan19 4014836281 11 = true := by decide +kernel
private theorem ok_4014836281_12 : scan19 4014836281 12 = true := by decide +kernel
private theorem ok_4014836281_15 : scan19 4014836281 15 = true := by decide +kernel
private theorem ok_4014836281 : scan restMasks prefixMod 4014836281 = true := by
  apply scan_of_t19 4014836281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4014836281_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4014836281_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4014836281_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4014836281_10
  · exact ok_4014836281_11
  · exact ok_4014836281_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4014836281_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4047694561_2 : scan19 4047694561 2 = true := by decide +kernel
private theorem ok_4047694561_3 : scan19 4047694561 3 = true := by decide +kernel
private theorem ok_4047694561_4 : scan19 4047694561 4 = true := by decide +kernel
private theorem ok_4047694561_7 : scan19 4047694561 7 = true := by decide +kernel
private theorem ok_4047694561_12 : scan19 4047694561 12 = true := by decide +kernel
private theorem ok_4047694561_14 : scan19 4047694561 14 = true := by decide +kernel
private theorem ok_4047694561_17 : scan19 4047694561 17 = true := by decide +kernel
private theorem ok_4047694561 : scan restMasks prefixMod 4047694561 = true := by
  apply scan_of_t19 4047694561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4047694561_2
  · exact ok_4047694561_3
  · exact ok_4047694561_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4047694561_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4047694561_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4047694561_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4047694561_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4052706841_0 : scan19 4052706841 0 = true := by decide +kernel
private theorem ok_4052706841_4 : scan19 4052706841 4 = true := by decide +kernel
private theorem ok_4052706841_5 : scan19 4052706841 5 = true := by decide +kernel
private theorem ok_4052706841_6 : scan19 4052706841 6 = true := by decide +kernel
private theorem ok_4052706841_9 : scan19 4052706841 9 = true := by decide +kernel
private theorem ok_4052706841_14 : scan19 4052706841 14 = true := by decide +kernel
private theorem ok_4052706841_16 : scan19 4052706841 16 = true := by decide +kernel
private theorem ok_4052706841 : scan restMasks prefixMod 4052706841 = true := by
  apply scan_of_t19 4052706841
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4052706841_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4052706841_4
  · exact ok_4052706841_5
  · exact ok_4052706841_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4052706841_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4052706841_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4052706841_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4071920581_0 : scan19 4071920581 0 = true := by decide +kernel
private theorem ok_4071920581_1 : scan19 4071920581 1 = true := by decide +kernel
private theorem ok_4071920581_4 : scan19 4071920581 4 = true := by decide +kernel
private theorem ok_4071920581_9 : scan19 4071920581 9 = true := by decide +kernel
private theorem ok_4071920581_11 : scan19 4071920581 11 = true := by decide +kernel
private theorem ok_4071920581_14 : scan19 4071920581 14 = true := by decide +kernel
private theorem ok_4071920581_18 : scan19 4071920581 18 = true := by decide +kernel
private theorem ok_4071920581 : scan restMasks prefixMod 4071920581 = true := by
  apply scan_of_t19 4071920581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4071920581_0
  · exact ok_4071920581_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4071920581_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4071920581_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4071920581_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4071920581_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4071920581_18
private theorem ok_4083058981_0 : scan19 4083058981 0 = true := by decide +kernel
private theorem ok_4083058981_5 : scan19 4083058981 5 = true := by decide +kernel
private theorem ok_4083058981_7 : scan19 4083058981 7 = true := by decide +kernel
private theorem ok_4083058981_10 : scan19 4083058981 10 = true := by decide +kernel
private theorem ok_4083058981_14 : scan19 4083058981 14 = true := by decide +kernel
private theorem ok_4083058981_15 : scan19 4083058981 15 = true := by decide +kernel
private theorem ok_4083058981_16 : scan19 4083058981 16 = true := by decide +kernel
private theorem ok_4083058981 : scan restMasks prefixMod 4083058981 = true := by
  apply scan_of_t19 4083058981
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4083058981_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4083058981_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4083058981_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4083058981_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4083058981_14
  · exact ok_4083058981_15
  · exact ok_4083058981_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4116752641_0 : scan19 4116752641 0 = true := by decide +kernel
private theorem ok_4116752641_1 : scan19 4116752641 1 = true := by decide +kernel
private theorem ok_4116752641_2 : scan19 4116752641 2 = true := by decide +kernel
private theorem ok_4116752641_5 : scan19 4116752641 5 = true := by decide +kernel
private theorem ok_4116752641_10 : scan19 4116752641 10 = true := by decide +kernel
private theorem ok_4116752641_12 : scan19 4116752641 12 = true := by decide +kernel
private theorem ok_4116752641_15 : scan19 4116752641 15 = true := by decide +kernel
private theorem ok_4116752641 : scan restMasks prefixMod 4116752641 = true := by
  apply scan_of_t19 4116752641
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4116752641_0
  · exact ok_4116752641_1
  · exact ok_4116752641_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4116752641_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4116752641_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4116752641_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4116752641_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4123157221_2 : scan19 4123157221 2 = true := by decide +kernel
private theorem ok_4123157221_4 : scan19 4123157221 4 = true := by decide +kernel
private theorem ok_4123157221_7 : scan19 4123157221 7 = true := by decide +kernel
private theorem ok_4123157221_11 : scan19 4123157221 11 = true := by decide +kernel
private theorem ok_4123157221_12 : scan19 4123157221 12 = true := by decide +kernel
private theorem ok_4123157221_13 : scan19 4123157221 13 = true := by decide +kernel
private theorem ok_4123157221_16 : scan19 4123157221 16 = true := by decide +kernel
private theorem ok_4123157221 : scan restMasks prefixMod 4123157221 = true := by
  apply scan_of_t19 4123157221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4123157221_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4123157221_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4123157221_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4123157221_11
  · exact ok_4123157221_12
  · exact ok_4123157221_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4123157221_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4136523301_1 : scan19 4136523301 1 = true := by decide +kernel
private theorem ok_4136523301_3 : scan19 4136523301 3 = true := by decide +kernel
private theorem ok_4136523301_6 : scan19 4136523301 6 = true := by decide +kernel
private theorem ok_4136523301_10 : scan19 4136523301 10 = true := by decide +kernel
private theorem ok_4136523301_11 : scan19 4136523301 11 = true := by decide +kernel
private theorem ok_4136523301_12 : scan19 4136523301 12 = true := by decide +kernel
private theorem ok_4136523301_15 : scan19 4136523301 15 = true := by decide +kernel
private theorem ok_4136523301 : scan restMasks prefixMod 4136523301 = true := by
  apply scan_of_t19 4136523301
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4136523301_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4136523301_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4136523301_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4136523301_10
  · exact ok_4136523301_11
  · exact ok_4136523301_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4136523301_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4155737041_1 : scan19 4155737041 1 = true := by decide +kernel
private theorem ok_4155737041_5 : scan19 4155737041 5 = true := by decide +kernel
private theorem ok_4155737041_6 : scan19 4155737041 6 = true := by decide +kernel
private theorem ok_4155737041_7 : scan19 4155737041 7 = true := by decide +kernel
private theorem ok_4155737041_10 : scan19 4155737041 10 = true := by decide +kernel
private theorem ok_4155737041_15 : scan19 4155737041 15 = true := by decide +kernel
private theorem ok_4155737041_17 : scan19 4155737041 17 = true := by decide +kernel
private theorem ok_4155737041 : scan restMasks prefixMod 4155737041 = true := by
  apply scan_of_t19 4155737041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4155737041_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4155737041_5
  · exact ok_4155737041_6
  · exact ok_4155737041_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4155737041_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4155737041_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4155737041_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4200569101_2 : scan19 4200569101 2 = true := by decide +kernel
private theorem ok_4200569101_6 : scan19 4200569101 6 = true := by decide +kernel
private theorem ok_4200569101_7 : scan19 4200569101 7 = true := by decide +kernel
private theorem ok_4200569101_8 : scan19 4200569101 8 = true := by decide +kernel
private theorem ok_4200569101_11 : scan19 4200569101 11 = true := by decide +kernel
private theorem ok_4200569101_16 : scan19 4200569101 16 = true := by decide +kernel
private theorem ok_4200569101_18 : scan19 4200569101 18 = true := by decide +kernel
private theorem ok_4200569101 : scan restMasks prefixMod 4200569101 = true := by
  apply scan_of_t19 4200569101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4200569101_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4200569101_6
  · exact ok_4200569101_7
  · exact ok_4200569101_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4200569101_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4200569101_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4200569101_18
private theorem ok_4230364321_1 : scan19 4230364321 1 = true := by decide +kernel
private theorem ok_4230364321_2 : scan19 4230364321 2 = true := by decide +kernel
private theorem ok_4230364321_3 : scan19 4230364321 3 = true := by decide +kernel
private theorem ok_4230364321_6 : scan19 4230364321 6 = true := by decide +kernel
private theorem ok_4230364321_11 : scan19 4230364321 11 = true := by decide +kernel
private theorem ok_4230364321_13 : scan19 4230364321 13 = true := by decide +kernel
private theorem ok_4230364321_16 : scan19 4230364321 16 = true := by decide +kernel
private theorem ok_4230364321 : scan restMasks prefixMod 4230364321 = true := by
  apply scan_of_t19 4230364321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4230364321_1
  · exact ok_4230364321_2
  · exact ok_4230364321_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4230364321_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4230364321_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4230364321_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4230364321_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4278259441_0 : scan19 4278259441 0 = true := by decide +kernel
private theorem ok_4278259441_1 : scan19 4278259441 1 = true := by decide +kernel
private theorem ok_4278259441_4 : scan19 4278259441 4 = true := by decide +kernel
private theorem ok_4278259441_9 : scan19 4278259441 9 = true := by decide +kernel
private theorem ok_4278259441_11 : scan19 4278259441 11 = true := by decide +kernel
private theorem ok_4278259441_14 : scan19 4278259441 14 = true := by decide +kernel
private theorem ok_4278259441_18 : scan19 4278259441 18 = true := by decide +kernel
private theorem ok_4278259441 : scan restMasks prefixMod 4278259441 = true := by
  apply scan_of_t19 4278259441
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4278259441_0
  · exact ok_4278259441_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4278259441_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4278259441_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4278259441_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4278259441_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4278259441_18
private theorem ok_4288005541_1 : scan19 4288005541 1 = true := by decide +kernel
private theorem ok_4288005541_5 : scan19 4288005541 5 = true := by decide +kernel
private theorem ok_4288005541_6 : scan19 4288005541 6 = true := by decide +kernel
private theorem ok_4288005541_7 : scan19 4288005541 7 = true := by decide +kernel
private theorem ok_4288005541_10 : scan19 4288005541 10 = true := by decide +kernel
private theorem ok_4288005541_15 : scan19 4288005541 15 = true := by decide +kernel
private theorem ok_4288005541_17 : scan19 4288005541 17 = true := by decide +kernel
private theorem ok_4288005541 : scan restMasks prefixMod 4288005541 = true := by
  apply scan_of_t19 4288005541
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4288005541_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4288005541_5
  · exact ok_4288005541_6
  · exact ok_4288005541_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4288005541_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4288005541_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4288005541_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4303042381_2 : scan19 4303042381 2 = true := by decide +kernel
private theorem ok_4303042381_4 : scan19 4303042381 4 = true := by decide +kernel
private theorem ok_4303042381_7 : scan19 4303042381 7 = true := by decide +kernel
private theorem ok_4303042381_11 : scan19 4303042381 11 = true := by decide +kernel
private theorem ok_4303042381_12 : scan19 4303042381 12 = true := by decide +kernel
private theorem ok_4303042381_13 : scan19 4303042381 13 = true := by decide +kernel
private theorem ok_4303042381_16 : scan19 4303042381 16 = true := by decide +kernel
private theorem ok_4303042381 : scan restMasks prefixMod 4303042381 = true := by
  apply scan_of_t19 4303042381
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4303042381_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4303042381_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4303042381_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4303042381_11
  · exact ok_4303042381_12
  · exact ok_4303042381_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4303042381_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4323091501_0 : scan19 4323091501 0 = true := by decide +kernel
private theorem ok_4323091501_1 : scan19 4323091501 1 = true := by decide +kernel
private theorem ok_4323091501_2 : scan19 4323091501 2 = true := by decide +kernel
private theorem ok_4323091501_5 : scan19 4323091501 5 = true := by decide +kernel
private theorem ok_4323091501_10 : scan19 4323091501 10 = true := by decide +kernel
private theorem ok_4323091501_12 : scan19 4323091501 12 = true := by decide +kernel
private theorem ok_4323091501_15 : scan19 4323091501 15 = true := by decide +kernel
private theorem ok_4323091501 : scan restMasks prefixMod 4323091501 = true := by
  apply scan_of_t19 4323091501
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4323091501_0
  · exact ok_4323091501_1
  · exact ok_4323091501_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4323091501_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4323091501_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4323091501_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4323091501_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4347317521_2 : scan19 4347317521 2 = true := by decide +kernel
private theorem ok_4347317521_7 : scan19 4347317521 7 = true := by decide +kernel
private theorem ok_4347317521_9 : scan19 4347317521 9 = true := by decide +kernel
private theorem ok_4347317521_12 : scan19 4347317521 12 = true := by decide +kernel
private theorem ok_4347317521_16 : scan19 4347317521 16 = true := by decide +kernel
private theorem ok_4347317521_17 : scan19 4347317521 17 = true := by decide +kernel
private theorem ok_4347317521_18 : scan19 4347317521 18 = true := by decide +kernel
private theorem ok_4347317521 : scan restMasks prefixMod 4347317521 = true := by
  apply scan_of_t19 4347317521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4347317521_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4347317521_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4347317521_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4347317521_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4347317521_16
  · exact ok_4347317521_17
  · exact ok_4347317521_18
private theorem ok_4367088181_0 : scan19 4367088181 0 = true := by decide +kernel
private theorem ok_4367088181_3 : scan19 4367088181 3 = true := by decide +kernel
private theorem ok_4367088181_7 : scan19 4367088181 7 = true := by decide +kernel
private theorem ok_4367088181_8 : scan19 4367088181 8 = true := by decide +kernel
private theorem ok_4367088181_9 : scan19 4367088181 9 = true := by decide +kernel
private theorem ok_4367088181_12 : scan19 4367088181 12 = true := by decide +kernel
private theorem ok_4367088181_17 : scan19 4367088181 17 = true := by decide +kernel
private theorem ok_4367088181 : scan restMasks prefixMod 4367088181 = true := by
  apply scan_of_t19 4367088181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4367088181_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4367088181_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4367088181_7
  · exact ok_4367088181_8
  · exact ok_4367088181_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4367088181_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4367088181_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4399946461_0 : scan19 4399946461 0 = true := by decide +kernel
private theorem ok_4399946461_1 : scan19 4399946461 1 = true := by decide +kernel
private theorem ok_4399946461_4 : scan19 4399946461 4 = true := by decide +kernel
private theorem ok_4399946461_9 : scan19 4399946461 9 = true := by decide +kernel
private theorem ok_4399946461_11 : scan19 4399946461 11 = true := by decide +kernel
private theorem ok_4399946461_14 : scan19 4399946461 14 = true := by decide +kernel
private theorem ok_4399946461_18 : scan19 4399946461 18 = true := by decide +kernel
private theorem ok_4399946461 : scan restMasks prefixMod 4399946461 = true := by
  apply scan_of_t19 4399946461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4399946461_0
  · exact ok_4399946461_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4399946461_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4399946461_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4399946461_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4399946461_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4399946461_18
private theorem ok_4411920241_1 : scan19 4411920241 1 = true := by decide +kernel
private theorem ok_4411920241_4 : scan19 4411920241 4 = true := by decide +kernel
private theorem ok_4411920241_8 : scan19 4411920241 8 = true := by decide +kernel
private theorem ok_4411920241_9 : scan19 4411920241 9 = true := by decide +kernel
private theorem ok_4411920241_10 : scan19 4411920241 10 = true := by decide +kernel
private theorem ok_4411920241_13 : scan19 4411920241 13 = true := by decide +kernel
private theorem ok_4411920241_18 : scan19 4411920241 18 = true := by decide +kernel
private theorem ok_4411920241 : scan restMasks prefixMod 4411920241 = true := by
  apply scan_of_t19 4411920241
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4411920241_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4411920241_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4411920241_8
  · exact ok_4411920241_9
  · exact ok_4411920241_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4411920241_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4411920241_18
private theorem ok_4416097141_2 : scan19 4416097141 2 = true := by decide +kernel
private theorem ok_4416097141_7 : scan19 4416097141 7 = true := by decide +kernel
private theorem ok_4416097141_9 : scan19 4416097141 9 = true := by decide +kernel
private theorem ok_4416097141_12 : scan19 4416097141 12 = true := by decide +kernel
private theorem ok_4416097141_16 : scan19 4416097141 16 = true := by decide +kernel
private theorem ok_4416097141_17 : scan19 4416097141 17 = true := by decide +kernel
private theorem ok_4416097141_18 : scan19 4416097141 18 = true := by decide +kernel
private theorem ok_4416097141 : scan restMasks prefixMod 4416097141 = true := by
  apply scan_of_t19 4416097141
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4416097141_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4416097141_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4416097141_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4416097141_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4416097141_16
  · exact ok_4416097141_17
  · exact ok_4416097141_18
private theorem ok_4419160201_4 : scan19 4419160201 4 = true := by decide +kernel
private theorem ok_4419160201_6 : scan19 4419160201 6 = true := by decide +kernel
private theorem ok_4419160201_9 : scan19 4419160201 9 = true := by decide +kernel
private theorem ok_4419160201_13 : scan19 4419160201 13 = true := by decide +kernel
private theorem ok_4419160201_14 : scan19 4419160201 14 = true := by decide +kernel
private theorem ok_4419160201_15 : scan19 4419160201 15 = true := by decide +kernel
private theorem ok_4419160201_18 : scan19 4419160201 18 = true := by decide +kernel
private theorem ok_4419160201 : scan restMasks prefixMod 4419160201 = true := by
  apply scan_of_t19 4419160201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4419160201_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4419160201_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4419160201_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4419160201_13
  · exact ok_4419160201_14
  · exact ok_4419160201_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4419160201_18
private theorem ok_4424172481_1 : scan19 4424172481 1 = true := by decide +kernel
private theorem ok_4424172481_6 : scan19 4424172481 6 = true := by decide +kernel
private theorem ok_4424172481_8 : scan19 4424172481 8 = true := by decide +kernel
private theorem ok_4424172481_11 : scan19 4424172481 11 = true := by decide +kernel
private theorem ok_4424172481_15 : scan19 4424172481 15 = true := by decide +kernel
private theorem ok_4424172481_16 : scan19 4424172481 16 = true := by decide +kernel
private theorem ok_4424172481_17 : scan19 4424172481 17 = true := by decide +kernel
private theorem ok_4424172481 : scan restMasks prefixMod 4424172481 = true := by
  apply scan_of_t19 4424172481
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4424172481_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4424172481_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4424172481_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4424172481_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4424172481_15
  · exact ok_4424172481_16
  · exact ok_4424172481_17
  · simp [scan19, fastBit, prefixMod]

def shardList10 : List ℕ := [3975851881,4002027121,4014836281,4047694561,4052706841,4071920581,4083058981,4116752641,4123157221,4136523301,4155737041,4200569101,4230364321,4278259441,4288005541,4303042381,4323091501,4347317521,4367088181,4399946461,4411920241,4416097141,4419160201,4424172481]
theorem shard10_ok : shardList10.all (scan restMasks prefixMod) = true := by
  simp only [shardList10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_3975851881, ok_4002027121, ok_4014836281, ok_4047694561, ok_4052706841, ok_4071920581, ok_4083058981, ok_4116752641, ok_4123157221, ok_4136523301, ok_4155737041, ok_4200569101, ok_4230364321, ok_4278259441, ok_4288005541, ok_4303042381, ok_4323091501, ok_4347317521, ok_4367088181, ok_4399946461, ok_4411920241, ok_4416097141, ok_4419160201, ok_4424172481⟩

end SierpinskiBitmapRange19
