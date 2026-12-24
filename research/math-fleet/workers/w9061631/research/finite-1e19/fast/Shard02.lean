import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard02 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_771891121_1 : scan19 771891121 1 = true := by decide +kernel
private theorem ok_771891121_4 : scan19 771891121 4 = true := by decide +kernel
private theorem ok_771891121_8 : scan19 771891121 8 = true := by decide +kernel
private theorem ok_771891121_9 : scan19 771891121 9 = true := by decide +kernel
private theorem ok_771891121_10 : scan19 771891121 10 = true := by decide +kernel
private theorem ok_771891121_13 : scan19 771891121 13 = true := by decide +kernel
private theorem ok_771891121_18 : scan19 771891121 18 = true := by decide +kernel
private theorem ok_771891121 : scan restMasks prefixMod 771891121 = true := by
  apply scan_of_t19 771891121
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_771891121_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_771891121_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_771891121_8
  · exact ok_771891121_9
  · exact ok_771891121_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_771891121_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_771891121_18
private theorem ok_818393941_2 : scan19 818393941 2 = true := by decide +kernel
private theorem ok_818393941_7 : scan19 818393941 7 = true := by decide +kernel
private theorem ok_818393941_9 : scan19 818393941 9 = true := by decide +kernel
private theorem ok_818393941_12 : scan19 818393941 12 = true := by decide +kernel
private theorem ok_818393941_16 : scan19 818393941 16 = true := by decide +kernel
private theorem ok_818393941_17 : scan19 818393941 17 = true := by decide +kernel
private theorem ok_818393941_18 : scan19 818393941 18 = true := by decide +kernel
private theorem ok_818393941 : scan restMasks prefixMod 818393941 = true := by
  apply scan_of_t19 818393941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_818393941_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_818393941_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_818393941_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_818393941_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_818393941_16
  · exact ok_818393941_17
  · exact ok_818393941_18
private theorem ok_819786241_2 : scan19 819786241 2 = true := by decide +kernel
private theorem ok_819786241_6 : scan19 819786241 6 = true := by decide +kernel
private theorem ok_819786241_7 : scan19 819786241 7 = true := by decide +kernel
private theorem ok_819786241_8 : scan19 819786241 8 = true := by decide +kernel
private theorem ok_819786241_11 : scan19 819786241 11 = true := by decide +kernel
private theorem ok_819786241_16 : scan19 819786241 16 = true := by decide +kernel
private theorem ok_819786241_18 : scan19 819786241 18 = true := by decide +kernel
private theorem ok_819786241 : scan restMasks prefixMod 819786241 = true := by
  apply scan_of_t19 819786241
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_819786241_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_819786241_6
  · exact ok_819786241_7
  · exact ok_819786241_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_819786241_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_819786241_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_819786241_18
private theorem ok_831760021_1 : scan19 831760021 1 = true := by decide +kernel
private theorem ok_831760021_6 : scan19 831760021 6 = true := by decide +kernel
private theorem ok_831760021_8 : scan19 831760021 8 = true := by decide +kernel
private theorem ok_831760021_11 : scan19 831760021 11 = true := by decide +kernel
private theorem ok_831760021_15 : scan19 831760021 15 = true := by decide +kernel
private theorem ok_831760021_16 : scan19 831760021 16 = true := by decide +kernel
private theorem ok_831760021_17 : scan19 831760021 17 = true := by decide +kernel
private theorem ok_831760021 : scan restMasks prefixMod 831760021 = true := by
  apply scan_of_t19 831760021
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_831760021_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_831760021_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_831760021_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_831760021_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_831760021_15
  · exact ok_831760021_16
  · exact ok_831760021_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_835936921_0 : scan19 835936921 0 = true := by decide +kernel
private theorem ok_835936921_4 : scan19 835936921 4 = true := by decide +kernel
private theorem ok_835936921_5 : scan19 835936921 5 = true := by decide +kernel
private theorem ok_835936921_6 : scan19 835936921 6 = true := by decide +kernel
private theorem ok_835936921_9 : scan19 835936921 9 = true := by decide +kernel
private theorem ok_835936921_14 : scan19 835936921 14 = true := by decide +kernel
private theorem ok_835936921_16 : scan19 835936921 16 = true := by decide +kernel
private theorem ok_835936921 : scan restMasks prefixMod 835936921 = true := by
  apply scan_of_t19 835936921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_835936921_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_835936921_4
  · exact ok_835936921_5
  · exact ok_835936921_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_835936921_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_835936921_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_835936921_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_838164601_0 : scan19 838164601 0 = true := by decide +kernel
private theorem ok_838164601_3 : scan19 838164601 3 = true := by decide +kernel
private theorem ok_838164601_7 : scan19 838164601 7 = true := by decide +kernel
private theorem ok_838164601_8 : scan19 838164601 8 = true := by decide +kernel
private theorem ok_838164601_9 : scan19 838164601 9 = true := by decide +kernel
private theorem ok_838164601_12 : scan19 838164601 12 = true := by decide +kernel
private theorem ok_838164601_17 : scan19 838164601 17 = true := by decide +kernel
private theorem ok_838164601 : scan restMasks prefixMod 838164601 = true := by
  apply scan_of_t19 838164601
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_838164601_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_838164601_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_838164601_7
  · exact ok_838164601_8
  · exact ok_838164601_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_838164601_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_838164601_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_844012261_3 : scan19 844012261 3 = true := by decide +kernel
private theorem ok_844012261_4 : scan19 844012261 4 = true := by decide +kernel
private theorem ok_844012261_5 : scan19 844012261 5 = true := by decide +kernel
private theorem ok_844012261_8 : scan19 844012261 8 = true := by decide +kernel
private theorem ok_844012261_13 : scan19 844012261 13 = true := by decide +kernel
private theorem ok_844012261_15 : scan19 844012261 15 = true := by decide +kernel
private theorem ok_844012261_18 : scan19 844012261 18 = true := by decide +kernel
private theorem ok_844012261 : scan restMasks prefixMod 844012261 = true := by
  apply scan_of_t19 844012261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_844012261_3
  · exact ok_844012261_4
  · exact ok_844012261_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_844012261_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_844012261_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_844012261_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_844012261_18
private theorem ok_888844321_0 : scan19 888844321 0 = true := by decide +kernel
private theorem ok_888844321_4 : scan19 888844321 4 = true := by decide +kernel
private theorem ok_888844321_5 : scan19 888844321 5 = true := by decide +kernel
private theorem ok_888844321_6 : scan19 888844321 6 = true := by decide +kernel
private theorem ok_888844321_9 : scan19 888844321 9 = true := by decide +kernel
private theorem ok_888844321_14 : scan19 888844321 14 = true := by decide +kernel
private theorem ok_888844321_16 : scan19 888844321 16 = true := by decide +kernel
private theorem ok_888844321 : scan restMasks prefixMod 888844321 = true := by
  apply scan_of_t19 888844321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_888844321_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_888844321_4
  · exact ok_888844321_5
  · exact ok_888844321_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_888844321_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_888844321_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_888844321_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_890236621_4 : scan19 890236621 4 = true := by decide +kernel
private theorem ok_890236621_6 : scan19 890236621 6 = true := by decide +kernel
private theorem ok_890236621_9 : scan19 890236621 9 = true := by decide +kernel
private theorem ok_890236621_13 : scan19 890236621 13 = true := by decide +kernel
private theorem ok_890236621_14 : scan19 890236621 14 = true := by decide +kernel
private theorem ok_890236621_15 : scan19 890236621 15 = true := by decide +kernel
private theorem ok_890236621_18 : scan19 890236621 18 = true := by decide +kernel
private theorem ok_890236621 : scan restMasks prefixMod 890236621 = true := by
  apply scan_of_t19 890236621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_890236621_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_890236621_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_890236621_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_890236621_13
  · exact ok_890236621_14
  · exact ok_890236621_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_890236621_18
private theorem ok_914462641_1 : scan19 914462641 1 = true := by decide +kernel
private theorem ok_914462641_3 : scan19 914462641 3 = true := by decide +kernel
private theorem ok_914462641_6 : scan19 914462641 6 = true := by decide +kernel
private theorem ok_914462641_10 : scan19 914462641 10 = true := by decide +kernel
private theorem ok_914462641_11 : scan19 914462641 11 = true := by decide +kernel
private theorem ok_914462641_12 : scan19 914462641 12 = true := by decide +kernel
private theorem ok_914462641_15 : scan19 914462641 15 = true := by decide +kernel
private theorem ok_914462641 : scan restMasks prefixMod 914462641 = true := by
  apply scan_of_t19 914462641
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_914462641_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_914462641_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_914462641_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_914462641_10
  · exact ok_914462641_11
  · exact ok_914462641_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_914462641_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_925601041_2 : scan19 925601041 2 = true := by decide +kernel
private theorem ok_925601041_6 : scan19 925601041 6 = true := by decide +kernel
private theorem ok_925601041_7 : scan19 925601041 7 = true := by decide +kernel
private theorem ok_925601041_8 : scan19 925601041 8 = true := by decide +kernel
private theorem ok_925601041_11 : scan19 925601041 11 = true := by decide +kernel
private theorem ok_925601041_16 : scan19 925601041 16 = true := by decide +kernel
private theorem ok_925601041_18 : scan19 925601041 18 = true := by decide +kernel
private theorem ok_925601041 : scan restMasks prefixMod 925601041 = true := by
  apply scan_of_t19 925601041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_925601041_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_925601041_6
  · exact ok_925601041_7
  · exact ok_925601041_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_925601041_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_925601041_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_925601041_18
private theorem ok_959294701_2 : scan19 959294701 2 = true := by decide +kernel
private theorem ok_959294701_4 : scan19 959294701 4 = true := by decide +kernel
private theorem ok_959294701_7 : scan19 959294701 7 = true := by decide +kernel
private theorem ok_959294701_11 : scan19 959294701 11 = true := by decide +kernel
private theorem ok_959294701_12 : scan19 959294701 12 = true := by decide +kernel
private theorem ok_959294701_13 : scan19 959294701 13 = true := by decide +kernel
private theorem ok_959294701_16 : scan19 959294701 16 = true := by decide +kernel
private theorem ok_959294701 : scan restMasks prefixMod 959294701 = true := by
  apply scan_of_t19 959294701
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_959294701_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_959294701_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_959294701_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_959294701_11
  · exact ok_959294701_12
  · exact ok_959294701_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_959294701_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_970433101_0 : scan19 970433101 0 = true := by decide +kernel
private theorem ok_970433101_3 : scan19 970433101 3 = true := by decide +kernel
private theorem ok_970433101_7 : scan19 970433101 7 = true := by decide +kernel
private theorem ok_970433101_8 : scan19 970433101 8 = true := by decide +kernel
private theorem ok_970433101_9 : scan19 970433101 9 = true := by decide +kernel
private theorem ok_970433101_12 : scan19 970433101 12 = true := by decide +kernel
private theorem ok_970433101_17 : scan19 970433101 17 = true := by decide +kernel
private theorem ok_970433101 : scan restMasks prefixMod 970433101 = true := by
  apply scan_of_t19 970433101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_970433101_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_970433101_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_970433101_7
  · exact ok_970433101_8
  · exact ok_970433101_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_970433101_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_970433101_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_978508441_2 : scan19 978508441 2 = true := by decide +kernel
private theorem ok_978508441_6 : scan19 978508441 6 = true := by decide +kernel
private theorem ok_978508441_7 : scan19 978508441 7 = true := by decide +kernel
private theorem ok_978508441_8 : scan19 978508441 8 = true := by decide +kernel
private theorem ok_978508441_11 : scan19 978508441 11 = true := by decide +kernel
private theorem ok_978508441_16 : scan19 978508441 16 = true := by decide +kernel
private theorem ok_978508441_18 : scan19 978508441 18 = true := by decide +kernel
private theorem ok_978508441 : scan restMasks prefixMod 978508441 = true := by
  apply scan_of_t19 978508441
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_978508441_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_978508441_6
  · exact ok_978508441_7
  · exact ok_978508441_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_978508441_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_978508441_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_978508441_18
private theorem ok_998279101_2 : scan19 998279101 2 = true := by decide +kernel
private theorem ok_998279101_7 : scan19 998279101 7 = true := by decide +kernel
private theorem ok_998279101_9 : scan19 998279101 9 = true := by decide +kernel
private theorem ok_998279101_12 : scan19 998279101 12 = true := by decide +kernel
private theorem ok_998279101_16 : scan19 998279101 16 = true := by decide +kernel
private theorem ok_998279101_17 : scan19 998279101 17 = true := by decide +kernel
private theorem ok_998279101_18 : scan19 998279101 18 = true := by decide +kernel
private theorem ok_998279101 : scan restMasks prefixMod 998279101 = true := by
  apply scan_of_t19 998279101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_998279101_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_998279101_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_998279101_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_998279101_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_998279101_16
  · exact ok_998279101_17
  · exact ok_998279101_18
private theorem ok_1029745081_0 : scan19 1029745081 0 = true := by decide +kernel
private theorem ok_1029745081_1 : scan19 1029745081 1 = true := by decide +kernel
private theorem ok_1029745081_4 : scan19 1029745081 4 = true := by decide +kernel
private theorem ok_1029745081_9 : scan19 1029745081 9 = true := by decide +kernel
private theorem ok_1029745081_11 : scan19 1029745081 11 = true := by decide +kernel
private theorem ok_1029745081_14 : scan19 1029745081 14 = true := by decide +kernel
private theorem ok_1029745081_18 : scan19 1029745081 18 = true := by decide +kernel
private theorem ok_1029745081 : scan restMasks prefixMod 1029745081 = true := by
  apply scan_of_t19 1029745081
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1029745081_0
  · exact ok_1029745081_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1029745081_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1029745081_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1029745081_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1029745081_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1029745081_18
private theorem ok_1030302001_0 : scan19 1030302001 0 = true := by decide +kernel
private theorem ok_1030302001_5 : scan19 1030302001 5 = true := by decide +kernel
private theorem ok_1030302001_7 : scan19 1030302001 7 = true := by decide +kernel
private theorem ok_1030302001_10 : scan19 1030302001 10 = true := by decide +kernel
private theorem ok_1030302001_14 : scan19 1030302001 14 = true := by decide +kernel
private theorem ok_1030302001_15 : scan19 1030302001 15 = true := by decide +kernel
private theorem ok_1030302001_16 : scan19 1030302001 16 = true := by decide +kernel
private theorem ok_1030302001 : scan restMasks prefixMod 1030302001 = true := by
  apply scan_of_t19 1030302001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1030302001_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1030302001_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1030302001_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1030302001_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1030302001_14
  · exact ok_1030302001_15
  · exact ok_1030302001_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1043111161_0 : scan19 1043111161 0 = true := by decide +kernel
private theorem ok_1043111161_3 : scan19 1043111161 3 = true := by decide +kernel
private theorem ok_1043111161_8 : scan19 1043111161 8 = true := by decide +kernel
private theorem ok_1043111161_10 : scan19 1043111161 10 = true := by decide +kernel
private theorem ok_1043111161_13 : scan19 1043111161 13 = true := by decide +kernel
private theorem ok_1043111161_17 : scan19 1043111161 17 = true := by decide +kernel
private theorem ok_1043111161_18 : scan19 1043111161 18 = true := by decide +kernel
private theorem ok_1043111161 : scan restMasks prefixMod 1043111161 = true := by
  apply scan_of_t19 1043111161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1043111161_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1043111161_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1043111161_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1043111161_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1043111161_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1043111161_17
  · exact ok_1043111161_18
private theorem ok_1050351121_3 : scan19 1050351121 3 = true := by decide +kernel
private theorem ok_1050351121_4 : scan19 1050351121 4 = true := by decide +kernel
private theorem ok_1050351121_5 : scan19 1050351121 5 = true := by decide +kernel
private theorem ok_1050351121_8 : scan19 1050351121 8 = true := by decide +kernel
private theorem ok_1050351121_13 : scan19 1050351121 13 = true := by decide +kernel
private theorem ok_1050351121_15 : scan19 1050351121 15 = true := by decide +kernel
private theorem ok_1050351121_18 : scan19 1050351121 18 = true := by decide +kernel
private theorem ok_1050351121 : scan restMasks prefixMod 1050351121 = true := by
  apply scan_of_t19 1050351121
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1050351121_3
  · exact ok_1050351121_4
  · exact ok_1050351121_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1050351121_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1050351121_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1050351121_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1050351121_18
private theorem ok_1066501801_1 : scan19 1066501801 1 = true := by decide +kernel
private theorem ok_1066501801_2 : scan19 1066501801 2 = true := by decide +kernel
private theorem ok_1066501801_3 : scan19 1066501801 3 = true := by decide +kernel
private theorem ok_1066501801_6 : scan19 1066501801 6 = true := by decide +kernel
private theorem ok_1066501801_11 : scan19 1066501801 11 = true := by decide +kernel
private theorem ok_1066501801_13 : scan19 1066501801 13 = true := by decide +kernel
private theorem ok_1066501801_16 : scan19 1066501801 16 = true := by decide +kernel
private theorem ok_1066501801 : scan restMasks prefixMod 1066501801 = true := by
  apply scan_of_t19 1066501801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1066501801_1
  · exact ok_1066501801_2
  · exact ok_1066501801_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1066501801_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1066501801_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1066501801_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1066501801_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1095183181_0 : scan19 1095183181 0 = true := by decide +kernel
private theorem ok_1095183181_4 : scan19 1095183181 4 = true := by decide +kernel
private theorem ok_1095183181_5 : scan19 1095183181 5 = true := by decide +kernel
private theorem ok_1095183181_6 : scan19 1095183181 6 = true := by decide +kernel
private theorem ok_1095183181_9 : scan19 1095183181 9 = true := by decide +kernel
private theorem ok_1095183181_14 : scan19 1095183181 14 = true := by decide +kernel
private theorem ok_1095183181_16 : scan19 1095183181 16 = true := by decide +kernel
private theorem ok_1095183181 : scan restMasks prefixMod 1095183181 = true := by
  apply scan_of_t19 1095183181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1095183181_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1095183181_4
  · exact ok_1095183181_5
  · exact ok_1095183181_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1095183181_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1095183181_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1095183181_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1111333861_2 : scan19 1111333861 2 = true := by decide +kernel
private theorem ok_1111333861_3 : scan19 1111333861 3 = true := by decide +kernel
private theorem ok_1111333861_4 : scan19 1111333861 4 = true := by decide +kernel
private theorem ok_1111333861_7 : scan19 1111333861 7 = true := by decide +kernel
private theorem ok_1111333861_12 : scan19 1111333861 12 = true := by decide +kernel
private theorem ok_1111333861_14 : scan19 1111333861 14 = true := by decide +kernel
private theorem ok_1111333861_17 : scan19 1111333861 17 = true := by decide +kernel
private theorem ok_1111333861 : scan restMasks prefixMod 1111333861 = true := by
  apply scan_of_t19 1111333861
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1111333861_2
  · exact ok_1111333861_3
  · exact ok_1111333861_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1111333861_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1111333861_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1111333861_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1111333861_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1114396921_0 : scan19 1114396921 0 = true := by decide +kernel
private theorem ok_1114396921_1 : scan19 1114396921 1 = true := by decide +kernel
private theorem ok_1114396921_4 : scan19 1114396921 4 = true := by decide +kernel
private theorem ok_1114396921_9 : scan19 1114396921 9 = true := by decide +kernel
private theorem ok_1114396921_11 : scan19 1114396921 11 = true := by decide +kernel
private theorem ok_1114396921_14 : scan19 1114396921 14 = true := by decide +kernel
private theorem ok_1114396921_18 : scan19 1114396921 18 = true := by decide +kernel
private theorem ok_1114396921 : scan restMasks prefixMod 1114396921 = true := by
  apply scan_of_t19 1114396921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1114396921_0
  · exact ok_1114396921_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1114396921_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1114396921_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1114396921_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1114396921_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1114396921_18
private theorem ok_1119409201_1 : scan19 1119409201 1 = true := by decide +kernel
private theorem ok_1119409201_2 : scan19 1119409201 2 = true := by decide +kernel
private theorem ok_1119409201_3 : scan19 1119409201 3 = true := by decide +kernel
private theorem ok_1119409201_6 : scan19 1119409201 6 = true := by decide +kernel
private theorem ok_1119409201_11 : scan19 1119409201 11 = true := by decide +kernel
private theorem ok_1119409201_13 : scan19 1119409201 13 = true := by decide +kernel
private theorem ok_1119409201_16 : scan19 1119409201 16 = true := by decide +kernel
private theorem ok_1119409201 : scan restMasks prefixMod 1119409201 = true := by
  apply scan_of_t19 1119409201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1119409201_1
  · exact ok_1119409201_2
  · exact ok_1119409201_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1119409201_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1119409201_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1119409201_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1119409201_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]

def shardList02 : List ℕ := [771891121,818393941,819786241,831760021,835936921,838164601,844012261,888844321,890236621,914462641,925601041,959294701,970433101,978508441,998279101,1029745081,1030302001,1043111161,1050351121,1066501801,1095183181,1111333861,1114396921,1119409201]
theorem shard02_ok : shardList02.all (scan restMasks prefixMod) = true := by
  simp only [shardList02, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_771891121, ok_818393941, ok_819786241, ok_831760021, ok_835936921, ok_838164601, ok_844012261, ok_888844321, ok_890236621, ok_914462641, ok_925601041, ok_959294701, ok_970433101, ok_978508441, ok_998279101, ok_1029745081, ok_1030302001, ok_1043111161, ok_1050351121, ok_1066501801, ok_1095183181, ok_1111333861, ok_1114396921, ok_1119409201⟩

end SierpinskiBitmapRange19
