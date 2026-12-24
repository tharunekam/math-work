import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard03 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_1143356761_0 : scan19 1143356761 0 = true := by decide +kernel
private theorem ok_1143356761_1 : scan19 1143356761 1 = true := by decide +kernel
private theorem ok_1143356761_2 : scan19 1143356761 2 = true := by decide +kernel
private theorem ok_1143356761_5 : scan19 1143356761 5 = true := by decide +kernel
private theorem ok_1143356761_10 : scan19 1143356761 10 = true := by decide +kernel
private theorem ok_1143356761_12 : scan19 1143356761 12 = true := by decide +kernel
private theorem ok_1143356761_15 : scan19 1143356761 15 = true := by decide +kernel
private theorem ok_1143356761 : scan restMasks prefixMod 1143356761 = true := by
  apply scan_of_t19 1143356761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1143356761_0
  · exact ok_1143356761_1
  · exact ok_1143356761_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1143356761_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1143356761_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1143356761_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1143356761_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1164241261_2 : scan19 1164241261 2 = true := by decide +kernel
private theorem ok_1164241261_3 : scan19 1164241261 3 = true := by decide +kernel
private theorem ok_1164241261_4 : scan19 1164241261 4 = true := by decide +kernel
private theorem ok_1164241261_7 : scan19 1164241261 7 = true := by decide +kernel
private theorem ok_1164241261_12 : scan19 1164241261 12 = true := by decide +kernel
private theorem ok_1164241261_14 : scan19 1164241261 14 = true := by decide +kernel
private theorem ok_1164241261_17 : scan19 1164241261 17 = true := by decide +kernel
private theorem ok_1164241261 : scan restMasks prefixMod 1164241261 = true := by
  apply scan_of_t19 1164241261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1164241261_2
  · exact ok_1164241261_3
  · exact ok_1164241261_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1164241261_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1164241261_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1164241261_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1164241261_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1165633561_2 : scan19 1165633561 2 = true := by decide +kernel
private theorem ok_1165633561_4 : scan19 1165633561 4 = true := by decide +kernel
private theorem ok_1165633561_7 : scan19 1165633561 7 = true := by decide +kernel
private theorem ok_1165633561_11 : scan19 1165633561 11 = true := by decide +kernel
private theorem ok_1165633561_12 : scan19 1165633561 12 = true := by decide +kernel
private theorem ok_1165633561_13 : scan19 1165633561 13 = true := by decide +kernel
private theorem ok_1165633561_16 : scan19 1165633561 16 = true := by decide +kernel
private theorem ok_1165633561 : scan restMasks prefixMod 1165633561 = true := by
  apply scan_of_t19 1165633561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1165633561_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1165633561_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1165633561_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1165633561_11
  · exact ok_1165633561_12
  · exact ok_1165633561_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1165633561_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1189859581_1 : scan19 1189859581 1 = true := by decide +kernel
private theorem ok_1189859581_4 : scan19 1189859581 4 = true := by decide +kernel
private theorem ok_1189859581_8 : scan19 1189859581 8 = true := by decide +kernel
private theorem ok_1189859581_9 : scan19 1189859581 9 = true := by decide +kernel
private theorem ok_1189859581_10 : scan19 1189859581 10 = true := by decide +kernel
private theorem ok_1189859581_13 : scan19 1189859581 13 = true := by decide +kernel
private theorem ok_1189859581_18 : scan19 1189859581 18 = true := by decide +kernel
private theorem ok_1189859581 : scan restMasks prefixMod 1189859581 = true := by
  apply scan_of_t19 1189859581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1189859581_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1189859581_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1189859581_8
  · exact ok_1189859581_9
  · exact ok_1189859581_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1189859581_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1189859581_18
private theorem ok_1191251881_0 : scan19 1191251881 0 = true := by decide +kernel
private theorem ok_1191251881_3 : scan19 1191251881 3 = true := by decide +kernel
private theorem ok_1191251881_8 : scan19 1191251881 8 = true := by decide +kernel
private theorem ok_1191251881_10 : scan19 1191251881 10 = true := by decide +kernel
private theorem ok_1191251881_13 : scan19 1191251881 13 = true := by decide +kernel
private theorem ok_1191251881_17 : scan19 1191251881 17 = true := by decide +kernel
private theorem ok_1191251881_18 : scan19 1191251881 18 = true := by decide +kernel
private theorem ok_1191251881 : scan restMasks prefixMod 1191251881 = true := by
  apply scan_of_t19 1191251881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1191251881_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1191251881_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1191251881_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1191251881_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1191251881_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1191251881_17
  · exact ok_1191251881_18
private theorem ok_1203225661_0 : scan19 1203225661 0 = true := by decide +kernel
private theorem ok_1203225661_3 : scan19 1203225661 3 = true := by decide +kernel
private theorem ok_1203225661_7 : scan19 1203225661 7 = true := by decide +kernel
private theorem ok_1203225661_8 : scan19 1203225661 8 = true := by decide +kernel
private theorem ok_1203225661_9 : scan19 1203225661 9 = true := by decide +kernel
private theorem ok_1203225661_12 : scan19 1203225661 12 = true := by decide +kernel
private theorem ok_1203225661_17 : scan19 1203225661 17 = true := by decide +kernel
private theorem ok_1203225661 : scan restMasks prefixMod 1203225661 = true := by
  apply scan_of_t19 1203225661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1203225661_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1203225661_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1203225661_7
  · exact ok_1203225661_8
  · exact ok_1203225661_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1203225661_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1203225661_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1236083941_0 : scan19 1236083941 0 = true := by decide +kernel
private theorem ok_1236083941_1 : scan19 1236083941 1 = true := by decide +kernel
private theorem ok_1236083941_4 : scan19 1236083941 4 = true := by decide +kernel
private theorem ok_1236083941_9 : scan19 1236083941 9 = true := by decide +kernel
private theorem ok_1236083941_11 : scan19 1236083941 11 = true := by decide +kernel
private theorem ok_1236083941_14 : scan19 1236083941 14 = true := by decide +kernel
private theorem ok_1236083941_18 : scan19 1236083941 18 = true := by decide +kernel
private theorem ok_1236083941 : scan restMasks prefixMod 1236083941 = true := by
  apply scan_of_t19 1236083941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1236083941_0
  · exact ok_1236083941_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1236083941_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1236083941_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1236083941_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1236083941_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1236083941_18
private theorem ok_1258639201_1 : scan19 1258639201 1 = true := by decide +kernel
private theorem ok_1258639201_4 : scan19 1258639201 4 = true := by decide +kernel
private theorem ok_1258639201_8 : scan19 1258639201 8 = true := by decide +kernel
private theorem ok_1258639201_9 : scan19 1258639201 9 = true := by decide +kernel
private theorem ok_1258639201_10 : scan19 1258639201 10 = true := by decide +kernel
private theorem ok_1258639201_13 : scan19 1258639201 13 = true := by decide +kernel
private theorem ok_1258639201_18 : scan19 1258639201 18 = true := by decide +kernel
private theorem ok_1258639201 : scan restMasks prefixMod 1258639201 = true := by
  apply scan_of_t19 1258639201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1258639201_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1258639201_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1258639201_8
  · exact ok_1258639201_9
  · exact ok_1258639201_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1258639201_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1258639201_18
private theorem ok_1261702261_1 : scan19 1261702261 1 = true := by decide +kernel
private theorem ok_1261702261_5 : scan19 1261702261 5 = true := by decide +kernel
private theorem ok_1261702261_6 : scan19 1261702261 6 = true := by decide +kernel
private theorem ok_1261702261_7 : scan19 1261702261 7 = true := by decide +kernel
private theorem ok_1261702261_10 : scan19 1261702261 10 = true := by decide +kernel
private theorem ok_1261702261_15 : scan19 1261702261 15 = true := by decide +kernel
private theorem ok_1261702261_17 : scan19 1261702261 17 = true := by decide +kernel
private theorem ok_1261702261 : scan restMasks prefixMod 1261702261 = true := by
  apply scan_of_t19 1261702261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1261702261_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1261702261_5
  · exact ok_1261702261_6
  · exact ok_1261702261_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1261702261_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1261702261_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1261702261_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1277852941_3 : scan19 1277852941 3 = true := by decide +kernel
private theorem ok_1277852941_4 : scan19 1277852941 4 = true := by decide +kernel
private theorem ok_1277852941_5 : scan19 1277852941 5 = true := by decide +kernel
private theorem ok_1277852941_8 : scan19 1277852941 8 = true := by decide +kernel
private theorem ok_1277852941_13 : scan19 1277852941 13 = true := by decide +kernel
private theorem ok_1277852941_15 : scan19 1277852941 15 = true := by decide +kernel
private theorem ok_1277852941_18 : scan19 1277852941 18 = true := by decide +kernel
private theorem ok_1277852941 : scan restMasks prefixMod 1277852941 = true := by
  apply scan_of_t19 1277852941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1277852941_3
  · exact ok_1277852941_4
  · exact ok_1277852941_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1277852941_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1277852941_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1277852941_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1277852941_18
private theorem ok_1305142021_2 : scan19 1305142021 2 = true := by decide +kernel
private theorem ok_1305142021_7 : scan19 1305142021 7 = true := by decide +kernel
private theorem ok_1305142021_9 : scan19 1305142021 9 = true := by decide +kernel
private theorem ok_1305142021_12 : scan19 1305142021 12 = true := by decide +kernel
private theorem ok_1305142021_16 : scan19 1305142021 16 = true := by decide +kernel
private theorem ok_1305142021_17 : scan19 1305142021 17 = true := by decide +kernel
private theorem ok_1305142021_18 : scan19 1305142021 18 = true := by decide +kernel
private theorem ok_1305142021 : scan restMasks prefixMod 1305142021 = true := by
  apply scan_of_t19 1305142021
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1305142021_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1305142021_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1305142021_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1305142021_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1305142021_16
  · exact ok_1305142021_17
  · exact ok_1305142021_18
private theorem ok_1306534321_2 : scan19 1306534321 2 = true := by decide +kernel
private theorem ok_1306534321_6 : scan19 1306534321 6 = true := by decide +kernel
private theorem ok_1306534321_7 : scan19 1306534321 7 = true := by decide +kernel
private theorem ok_1306534321_8 : scan19 1306534321 8 = true := by decide +kernel
private theorem ok_1306534321_11 : scan19 1306534321 11 = true := by decide +kernel
private theorem ok_1306534321_16 : scan19 1306534321 16 = true := by decide +kernel
private theorem ok_1306534321_18 : scan19 1306534321 18 = true := by decide +kernel
private theorem ok_1306534321 : scan restMasks prefixMod 1306534321 = true := by
  apply scan_of_t19 1306534321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1306534321_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1306534321_6
  · exact ok_1306534321_7
  · exact ok_1306534321_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1306534321_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1306534321_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1306534321_18
private theorem ok_1322685001_0 : scan19 1322685001 0 = true := by decide +kernel
private theorem ok_1322685001_4 : scan19 1322685001 4 = true := by decide +kernel
private theorem ok_1322685001_5 : scan19 1322685001 5 = true := by decide +kernel
private theorem ok_1322685001_6 : scan19 1322685001 6 = true := by decide +kernel
private theorem ok_1322685001_9 : scan19 1322685001 9 = true := by decide +kernel
private theorem ok_1322685001_14 : scan19 1322685001 14 = true := by decide +kernel
private theorem ok_1322685001_16 : scan19 1322685001 16 = true := by decide +kernel
private theorem ok_1322685001 : scan restMasks prefixMod 1322685001 = true := by
  apply scan_of_t19 1322685001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1322685001_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1322685001_4
  · exact ok_1322685001_5
  · exact ok_1322685001_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1322685001_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1322685001_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1322685001_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1325748061_1 : scan19 1325748061 1 = true := by decide +kernel
private theorem ok_1325748061_2 : scan19 1325748061 2 = true := by decide +kernel
private theorem ok_1325748061_3 : scan19 1325748061 3 = true := by decide +kernel
private theorem ok_1325748061_6 : scan19 1325748061 6 = true := by decide +kernel
private theorem ok_1325748061_11 : scan19 1325748061 11 = true := by decide +kernel
private theorem ok_1325748061_13 : scan19 1325748061 13 = true := by decide +kernel
private theorem ok_1325748061_16 : scan19 1325748061 16 = true := by decide +kernel
private theorem ok_1325748061 : scan restMasks prefixMod 1325748061 = true := by
  apply scan_of_t19 1325748061
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1325748061_1
  · exact ok_1325748061_2
  · exact ok_1325748061_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1325748061_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1325748061_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1325748061_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1325748061_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1329089581_1 : scan19 1329089581 1 = true := by decide +kernel
private theorem ok_1329089581_6 : scan19 1329089581 6 = true := by decide +kernel
private theorem ok_1329089581_8 : scan19 1329089581 8 = true := by decide +kernel
private theorem ok_1329089581_11 : scan19 1329089581 11 = true := by decide +kernel
private theorem ok_1329089581_15 : scan19 1329089581 15 = true := by decide +kernel
private theorem ok_1329089581_16 : scan19 1329089581 16 = true := by decide +kernel
private theorem ok_1329089581_17 : scan19 1329089581 17 = true := by decide +kernel
private theorem ok_1329089581 : scan restMasks prefixMod 1329089581 = true := by
  apply scan_of_t19 1329089581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1329089581_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1329089581_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1329089581_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1329089581_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1329089581_15
  · exact ok_1329089581_16
  · exact ok_1329089581_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1341898741_0 : scan19 1341898741 0 = true := by decide +kernel
private theorem ok_1341898741_1 : scan19 1341898741 1 = true := by decide +kernel
private theorem ok_1341898741_4 : scan19 1341898741 4 = true := by decide +kernel
private theorem ok_1341898741_9 : scan19 1341898741 9 = true := by decide +kernel
private theorem ok_1341898741_11 : scan19 1341898741 11 = true := by decide +kernel
private theorem ok_1341898741_14 : scan19 1341898741 14 = true := by decide +kernel
private theorem ok_1341898741_18 : scan19 1341898741 18 = true := by decide +kernel
private theorem ok_1341898741 : scan restMasks prefixMod 1341898741 = true := by
  apply scan_of_t19 1341898741
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1341898741_0
  · exact ok_1341898741_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1341898741_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1341898741_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1341898741_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1341898741_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1341898741_18
private theorem ok_1376984701_4 : scan19 1376984701 4 = true := by decide +kernel
private theorem ok_1376984701_6 : scan19 1376984701 6 = true := by decide +kernel
private theorem ok_1376984701_9 : scan19 1376984701 9 = true := by decide +kernel
private theorem ok_1376984701_13 : scan19 1376984701 13 = true := by decide +kernel
private theorem ok_1376984701_14 : scan19 1376984701 14 = true := by decide +kernel
private theorem ok_1376984701_15 : scan19 1376984701 15 = true := by decide +kernel
private theorem ok_1376984701_18 : scan19 1376984701 18 = true := by decide +kernel
private theorem ok_1376984701 : scan restMasks prefixMod 1376984701 = true := by
  apply scan_of_t19 1376984701
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1376984701_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1376984701_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1376984701_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1376984701_13
  · exact ok_1376984701_14
  · exact ok_1376984701_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1376984701_18
private theorem ok_1388958481_3 : scan19 1388958481 3 = true := by decide +kernel
private theorem ok_1388958481_4 : scan19 1388958481 4 = true := by decide +kernel
private theorem ok_1388958481_5 : scan19 1388958481 5 = true := by decide +kernel
private theorem ok_1388958481_8 : scan19 1388958481 8 = true := by decide +kernel
private theorem ok_1388958481_13 : scan19 1388958481 13 = true := by decide +kernel
private theorem ok_1388958481_15 : scan19 1388958481 15 = true := by decide +kernel
private theorem ok_1388958481_18 : scan19 1388958481 18 = true := by decide +kernel
private theorem ok_1388958481 : scan restMasks prefixMod 1388958481 = true := by
  apply scan_of_t19 1388958481
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1388958481_3
  · exact ok_1388958481_4
  · exact ok_1388958481_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1388958481_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1388958481_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1388958481_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1388958481_18
private theorem ok_1393135381_2 : scan19 1393135381 2 = true := by decide +kernel
private theorem ok_1393135381_4 : scan19 1393135381 4 = true := by decide +kernel
private theorem ok_1393135381_7 : scan19 1393135381 7 = true := by decide +kernel
private theorem ok_1393135381_11 : scan19 1393135381 11 = true := by decide +kernel
private theorem ok_1393135381_12 : scan19 1393135381 12 = true := by decide +kernel
private theorem ok_1393135381_13 : scan19 1393135381 13 = true := by decide +kernel
private theorem ok_1393135381_16 : scan19 1393135381 16 = true := by decide +kernel
private theorem ok_1393135381 : scan restMasks prefixMod 1393135381 = true := by
  apply scan_of_t19 1393135381
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1393135381_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1393135381_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1393135381_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1393135381_11
  · exact ok_1393135381_12
  · exact ok_1393135381_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1393135381_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1401767641_2 : scan19 1401767641 2 = true := by decide +kernel
private theorem ok_1401767641_6 : scan19 1401767641 6 = true := by decide +kernel
private theorem ok_1401767641_7 : scan19 1401767641 7 = true := by decide +kernel
private theorem ok_1401767641_8 : scan19 1401767641 8 = true := by decide +kernel
private theorem ok_1401767641_11 : scan19 1401767641 11 = true := by decide +kernel
private theorem ok_1401767641_16 : scan19 1401767641 16 = true := by decide +kernel
private theorem ok_1401767641_18 : scan19 1401767641 18 = true := by decide +kernel
private theorem ok_1401767641 : scan restMasks prefixMod 1401767641 = true := by
  apply scan_of_t19 1401767641
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1401767641_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1401767641_6
  · exact ok_1401767641_7
  · exact ok_1401767641_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1401767641_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1401767641_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1401767641_18
private theorem ok_1452447361_3 : scan19 1452447361 3 = true := by decide +kernel
private theorem ok_1452447361_4 : scan19 1452447361 4 = true := by decide +kernel
private theorem ok_1452447361_5 : scan19 1452447361 5 = true := by decide +kernel
private theorem ok_1452447361_8 : scan19 1452447361 8 = true := by decide +kernel
private theorem ok_1452447361_13 : scan19 1452447361 13 = true := by decide +kernel
private theorem ok_1452447361_15 : scan19 1452447361 15 = true := by decide +kernel
private theorem ok_1452447361_18 : scan19 1452447361 18 = true := by decide +kernel
private theorem ok_1452447361 : scan restMasks prefixMod 1452447361 = true := by
  apply scan_of_t19 1452447361
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1452447361_3
  · exact ok_1452447361_4
  · exact ok_1452447361_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1452447361_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1452447361_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1452447361_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1452447361_18
private theorem ok_1463585761_0 : scan19 1463585761 0 = true := by decide +kernel
private theorem ok_1463585761_1 : scan19 1463585761 1 = true := by decide +kernel
private theorem ok_1463585761_4 : scan19 1463585761 4 = true := by decide +kernel
private theorem ok_1463585761_9 : scan19 1463585761 9 = true := by decide +kernel
private theorem ok_1463585761_11 : scan19 1463585761 11 = true := by decide +kernel
private theorem ok_1463585761_14 : scan19 1463585761 14 = true := by decide +kernel
private theorem ok_1463585761_18 : scan19 1463585761 18 = true := by decide +kernel
private theorem ok_1463585761 : scan restMasks prefixMod 1463585761 = true := by
  apply scan_of_t19 1463585761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1463585761_0
  · exact ok_1463585761_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1463585761_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1463585761_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1463585761_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1463585761_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1463585761_18
private theorem ok_1466648821_1 : scan19 1466648821 1 = true := by decide +kernel
private theorem ok_1466648821_6 : scan19 1466648821 6 = true := by decide +kernel
private theorem ok_1466648821_8 : scan19 1466648821 8 = true := by decide +kernel
private theorem ok_1466648821_11 : scan19 1466648821 11 = true := by decide +kernel
private theorem ok_1466648821_15 : scan19 1466648821 15 = true := by decide +kernel
private theorem ok_1466648821_16 : scan19 1466648821 16 = true := by decide +kernel
private theorem ok_1466648821_17 : scan19 1466648821 17 = true := by decide +kernel
private theorem ok_1466648821 : scan restMasks prefixMod 1466648821 = true := by
  apply scan_of_t19 1466648821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1466648821_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1466648821_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1466648821_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1466648821_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1466648821_15
  · exact ok_1466648821_16
  · exact ok_1466648821_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1510088581_0 : scan19 1510088581 0 = true := by decide +kernel
private theorem ok_1510088581_3 : scan19 1510088581 3 = true := by decide +kernel
private theorem ok_1510088581_7 : scan19 1510088581 7 = true := by decide +kernel
private theorem ok_1510088581_8 : scan19 1510088581 8 = true := by decide +kernel
private theorem ok_1510088581_9 : scan19 1510088581 9 = true := by decide +kernel
private theorem ok_1510088581_12 : scan19 1510088581 12 = true := by decide +kernel
private theorem ok_1510088581_17 : scan19 1510088581 17 = true := by decide +kernel
private theorem ok_1510088581 : scan restMasks prefixMod 1510088581 = true := by
  apply scan_of_t19 1510088581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1510088581_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1510088581_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1510088581_7
  · exact ok_1510088581_8
  · exact ok_1510088581_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1510088581_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1510088581_17
  · simp [scan19, fastBit, prefixMod]

def shardList03 : List ℕ := [1143356761,1164241261,1165633561,1189859581,1191251881,1203225661,1236083941,1258639201,1261702261,1277852941,1305142021,1306534321,1322685001,1325748061,1329089581,1341898741,1376984701,1388958481,1393135381,1401767641,1452447361,1463585761,1466648821,1510088581]
theorem shard03_ok : shardList03.all (scan restMasks prefixMod) = true := by
  simp only [shardList03, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_1143356761, ok_1164241261, ok_1165633561, ok_1189859581, ok_1191251881, ok_1203225661, ok_1236083941, ok_1258639201, ok_1261702261, ok_1277852941, ok_1305142021, ok_1306534321, ok_1322685001, ok_1325748061, ok_1329089581, ok_1341898741, ok_1376984701, ok_1388958481, ok_1393135381, ok_1401767641, ok_1452447361, ok_1463585761, ok_1466648821, ok_1510088581⟩

end SierpinskiBitmapRange19
