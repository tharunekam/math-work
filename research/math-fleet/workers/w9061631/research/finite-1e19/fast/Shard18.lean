import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard18 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_7109083801_2 : scan19 7109083801 2 = true := by decide +kernel
private theorem ok_7109083801_7 : scan19 7109083801 7 = true := by decide +kernel
private theorem ok_7109083801_9 : scan19 7109083801 9 = true := by decide +kernel
private theorem ok_7109083801_12 : scan19 7109083801 12 = true := by decide +kernel
private theorem ok_7109083801_16 : scan19 7109083801 16 = true := by decide +kernel
private theorem ok_7109083801_17 : scan19 7109083801 17 = true := by decide +kernel
private theorem ok_7109083801_18 : scan19 7109083801 18 = true := by decide +kernel
private theorem ok_7109083801 : scan restMasks prefixMod 7109083801 = true := by
  apply scan_of_t19 7109083801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7109083801_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7109083801_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7109083801_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7109083801_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7109083801_16
  · exact ok_7109083801_17
  · exact ok_7109083801_18
private theorem ok_7125234481_0 : scan19 7125234481 0 = true := by decide +kernel
private theorem ok_7125234481_5 : scan19 7125234481 5 = true := by decide +kernel
private theorem ok_7125234481_7 : scan19 7125234481 7 = true := by decide +kernel
private theorem ok_7125234481_10 : scan19 7125234481 10 = true := by decide +kernel
private theorem ok_7125234481_14 : scan19 7125234481 14 = true := by decide +kernel
private theorem ok_7125234481_15 : scan19 7125234481 15 = true := by decide +kernel
private theorem ok_7125234481_16 : scan19 7125234481 16 = true := by decide +kernel
private theorem ok_7125234481 : scan restMasks prefixMod 7125234481 = true := by
  apply scan_of_t19 7125234481
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7125234481_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7125234481_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7125234481_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7125234481_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7125234481_14
  · exact ok_7125234481_15
  · exact ok_7125234481_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7172294221_0 : scan19 7172294221 0 = true := by decide +kernel
private theorem ok_7172294221_1 : scan19 7172294221 1 = true := by decide +kernel
private theorem ok_7172294221_4 : scan19 7172294221 4 = true := by decide +kernel
private theorem ok_7172294221_9 : scan19 7172294221 9 = true := by decide +kernel
private theorem ok_7172294221_11 : scan19 7172294221 11 = true := by decide +kernel
private theorem ok_7172294221_14 : scan19 7172294221 14 = true := by decide +kernel
private theorem ok_7172294221_18 : scan19 7172294221 18 = true := by decide +kernel
private theorem ok_7172294221 : scan restMasks prefixMod 7172294221 = true := by
  apply scan_of_t19 7172294221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7172294221_0
  · exact ok_7172294221_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7172294221_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7172294221_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7172294221_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7172294221_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7172294221_18
private theorem ok_7202089441_4 : scan19 7202089441 4 = true := by decide +kernel
private theorem ok_7202089441_6 : scan19 7202089441 6 = true := by decide +kernel
private theorem ok_7202089441_9 : scan19 7202089441 9 = true := by decide +kernel
private theorem ok_7202089441_13 : scan19 7202089441 13 = true := by decide +kernel
private theorem ok_7202089441_14 : scan19 7202089441 14 = true := by decide +kernel
private theorem ok_7202089441_15 : scan19 7202089441 15 = true := by decide +kernel
private theorem ok_7202089441_18 : scan19 7202089441 18 = true := by decide +kernel
private theorem ok_7202089441 : scan restMasks prefixMod 7202089441 = true := by
  apply scan_of_t19 7202089441
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7202089441_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7202089441_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7202089441_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7202089441_13
  · exact ok_7202089441_14
  · exact ok_7202089441_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7202089441_18
private theorem ok_7224366241_1 : scan19 7224366241 1 = true := by decide +kernel
private theorem ok_7224366241_5 : scan19 7224366241 5 = true := by decide +kernel
private theorem ok_7224366241_6 : scan19 7224366241 6 = true := by decide +kernel
private theorem ok_7224366241_7 : scan19 7224366241 7 = true := by decide +kernel
private theorem ok_7224366241_10 : scan19 7224366241 10 = true := by decide +kernel
private theorem ok_7224366241_15 : scan19 7224366241 15 = true := by decide +kernel
private theorem ok_7224366241_17 : scan19 7224366241 17 = true := by decide +kernel
private theorem ok_7224366241 : scan restMasks prefixMod 7224366241 = true := by
  apply scan_of_t19 7224366241
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7224366241_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7224366241_5
  · exact ok_7224366241_6
  · exact ok_7224366241_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7224366241_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7224366241_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7224366241_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7248592261_2 : scan19 7248592261 2 = true := by decide +kernel
private theorem ok_7248592261_3 : scan19 7248592261 3 = true := by decide +kernel
private theorem ok_7248592261_4 : scan19 7248592261 4 = true := by decide +kernel
private theorem ok_7248592261_7 : scan19 7248592261 7 = true := by decide +kernel
private theorem ok_7248592261_12 : scan19 7248592261 12 = true := by decide +kernel
private theorem ok_7248592261_14 : scan19 7248592261 14 = true := by decide +kernel
private theorem ok_7248592261_17 : scan19 7248592261 17 = true := by decide +kernel
private theorem ok_7248592261 : scan restMasks prefixMod 7248592261 = true := by
  apply scan_of_t19 7248592261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7248592261_2
  · exact ok_7248592261_3
  · exact ok_7248592261_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7248592261_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7248592261_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7248592261_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7248592261_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7249984561_2 : scan19 7249984561 2 = true := by decide +kernel
private theorem ok_7249984561_4 : scan19 7249984561 4 = true := by decide +kernel
private theorem ok_7249984561_7 : scan19 7249984561 7 = true := by decide +kernel
private theorem ok_7249984561_11 : scan19 7249984561 11 = true := by decide +kernel
private theorem ok_7249984561_12 : scan19 7249984561 12 = true := by decide +kernel
private theorem ok_7249984561_13 : scan19 7249984561 13 = true := by decide +kernel
private theorem ok_7249984561_16 : scan19 7249984561 16 = true := by decide +kernel
private theorem ok_7249984561 : scan restMasks prefixMod 7249984561 = true := by
  apply scan_of_t19 7249984561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7249984561_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7249984561_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7249984561_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7249984561_11
  · exact ok_7249984561_12
  · exact ok_7249984561_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7249984561_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7259730661_0 : scan19 7259730661 0 = true := by decide +kernel
private theorem ok_7259730661_3 : scan19 7259730661 3 = true := by decide +kernel
private theorem ok_7259730661_8 : scan19 7259730661 8 = true := by decide +kernel
private theorem ok_7259730661_10 : scan19 7259730661 10 = true := by decide +kernel
private theorem ok_7259730661_13 : scan19 7259730661 13 = true := by decide +kernel
private theorem ok_7259730661_17 : scan19 7259730661 17 = true := by decide +kernel
private theorem ok_7259730661_18 : scan19 7259730661 18 = true := by decide +kernel
private theorem ok_7259730661 : scan restMasks prefixMod 7259730661 = true := by
  apply scan_of_t19 7259730661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7259730661_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7259730661_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7259730661_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7259730661_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7259730661_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7259730661_17
  · exact ok_7259730661_18
private theorem ok_7272539821_1 : scan19 7272539821 1 = true := by decide +kernel
private theorem ok_7272539821_2 : scan19 7272539821 2 = true := by decide +kernel
private theorem ok_7272539821_3 : scan19 7272539821 3 = true := by decide +kernel
private theorem ok_7272539821_6 : scan19 7272539821 6 = true := by decide +kernel
private theorem ok_7272539821_11 : scan19 7272539821 11 = true := by decide +kernel
private theorem ok_7272539821_13 : scan19 7272539821 13 = true := by decide +kernel
private theorem ok_7272539821_16 : scan19 7272539821 16 = true := by decide +kernel
private theorem ok_7272539821 : scan restMasks prefixMod 7272539821 = true := by
  apply scan_of_t19 7272539821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7272539821_1
  · exact ok_7272539821_2
  · exact ok_7272539821_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7272539821_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7272539821_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7272539821_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7272539821_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7280615161_0 : scan19 7280615161 0 = true := by decide +kernel
private theorem ok_7280615161_1 : scan19 7280615161 1 = true := by decide +kernel
private theorem ok_7280615161_2 : scan19 7280615161 2 = true := by decide +kernel
private theorem ok_7280615161_5 : scan19 7280615161 5 = true := by decide +kernel
private theorem ok_7280615161_10 : scan19 7280615161 10 = true := by decide +kernel
private theorem ok_7280615161_12 : scan19 7280615161 12 = true := by decide +kernel
private theorem ok_7280615161_15 : scan19 7280615161 15 = true := by decide +kernel
private theorem ok_7280615161 : scan restMasks prefixMod 7280615161 = true := by
  apply scan_of_t19 7280615161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7280615161_0
  · exact ok_7280615161_1
  · exact ok_7280615161_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7280615161_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7280615161_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7280615161_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7280615161_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7293424321_3 : scan19 7293424321 3 = true := by decide +kernel
private theorem ok_7293424321_4 : scan19 7293424321 4 = true := by decide +kernel
private theorem ok_7293424321_5 : scan19 7293424321 5 = true := by decide +kernel
private theorem ok_7293424321_8 : scan19 7293424321 8 = true := by decide +kernel
private theorem ok_7293424321_13 : scan19 7293424321 13 = true := by decide +kernel
private theorem ok_7293424321_15 : scan19 7293424321 15 = true := by decide +kernel
private theorem ok_7293424321_18 : scan19 7293424321 18 = true := by decide +kernel
private theorem ok_7293424321 : scan restMasks prefixMod 7293424321 = true := by
  apply scan_of_t19 7293424321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7293424321_3
  · exact ok_7293424321_4
  · exact ok_7293424321_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7293424321_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7293424321_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7293424321_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7293424321_18
private theorem ok_7294816621_3 : scan19 7294816621 3 = true := by decide +kernel
private theorem ok_7294816621_5 : scan19 7294816621 5 = true := by decide +kernel
private theorem ok_7294816621_8 : scan19 7294816621 8 = true := by decide +kernel
private theorem ok_7294816621_12 : scan19 7294816621 12 = true := by decide +kernel
private theorem ok_7294816621_13 : scan19 7294816621 13 = true := by decide +kernel
private theorem ok_7294816621_14 : scan19 7294816621 14 = true := by decide +kernel
private theorem ok_7294816621_17 : scan19 7294816621 17 = true := by decide +kernel
private theorem ok_7294816621 : scan restMasks prefixMod 7294816621 = true := by
  apply scan_of_t19 7294816621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7294816621_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7294816621_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7294816621_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7294816621_12
  · exact ok_7294816621_13
  · exact ok_7294816621_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7294816621_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7320434941_0 : scan19 7320434941 0 = true := by decide +kernel
private theorem ok_7320434941_1 : scan19 7320434941 1 = true := by decide +kernel
private theorem ok_7320434941_4 : scan19 7320434941 4 = true := by decide +kernel
private theorem ok_7320434941_9 : scan19 7320434941 9 = true := by decide +kernel
private theorem ok_7320434941_11 : scan19 7320434941 11 = true := by decide +kernel
private theorem ok_7320434941_14 : scan19 7320434941 14 = true := by decide +kernel
private theorem ok_7320434941_18 : scan19 7320434941 18 = true := by decide +kernel
private theorem ok_7320434941 : scan restMasks prefixMod 7320434941 = true := by
  apply scan_of_t19 7320434941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7320434941_0
  · exact ok_7320434941_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7320434941_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7320434941_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7320434941_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7320434941_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7320434941_18
private theorem ok_7332408721_1 : scan19 7332408721 1 = true := by decide +kernel
private theorem ok_7332408721_4 : scan19 7332408721 4 = true := by decide +kernel
private theorem ok_7332408721_8 : scan19 7332408721 8 = true := by decide +kernel
private theorem ok_7332408721_9 : scan19 7332408721 9 = true := by decide +kernel
private theorem ok_7332408721_10 : scan19 7332408721 10 = true := by decide +kernel
private theorem ok_7332408721_13 : scan19 7332408721 13 = true := by decide +kernel
private theorem ok_7332408721_18 : scan19 7332408721 18 = true := by decide +kernel
private theorem ok_7332408721 : scan restMasks prefixMod 7332408721 = true := by
  apply scan_of_t19 7332408721
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7332408721_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7332408721_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7332408721_8
  · exact ok_7332408721_9
  · exact ok_7332408721_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7332408721_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7332408721_18
private theorem ok_7336585621_2 : scan19 7336585621 2 = true := by decide +kernel
private theorem ok_7336585621_7 : scan19 7336585621 7 = true := by decide +kernel
private theorem ok_7336585621_9 : scan19 7336585621 9 = true := by decide +kernel
private theorem ok_7336585621_12 : scan19 7336585621 12 = true := by decide +kernel
private theorem ok_7336585621_16 : scan19 7336585621 16 = true := by decide +kernel
private theorem ok_7336585621_17 : scan19 7336585621 17 = true := by decide +kernel
private theorem ok_7336585621_18 : scan19 7336585621 18 = true := by decide +kernel
private theorem ok_7336585621 : scan restMasks prefixMod 7336585621 = true := by
  apply scan_of_t19 7336585621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7336585621_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7336585621_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7336585621_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7336585621_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7336585621_16
  · exact ok_7336585621_17
  · exact ok_7336585621_18
private theorem ok_7365267001_0 : scan19 7365267001 0 = true := by decide +kernel
private theorem ok_7365267001_1 : scan19 7365267001 1 = true := by decide +kernel
private theorem ok_7365267001_2 : scan19 7365267001 2 = true := by decide +kernel
private theorem ok_7365267001_5 : scan19 7365267001 5 = true := by decide +kernel
private theorem ok_7365267001_10 : scan19 7365267001 10 = true := by decide +kernel
private theorem ok_7365267001_12 : scan19 7365267001 12 = true := by decide +kernel
private theorem ok_7365267001_15 : scan19 7365267001 15 = true := by decide +kernel
private theorem ok_7365267001 : scan restMasks prefixMod 7365267001 = true := by
  apply scan_of_t19 7365267001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7365267001_0
  · exact ok_7365267001_1
  · exact ok_7365267001_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7365267001_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7365267001_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7365267001_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7365267001_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7381417681_0 : scan19 7381417681 0 = true := by decide +kernel
private theorem ok_7381417681_3 : scan19 7381417681 3 = true := by decide +kernel
private theorem ok_7381417681_8 : scan19 7381417681 8 = true := by decide +kernel
private theorem ok_7381417681_10 : scan19 7381417681 10 = true := by decide +kernel
private theorem ok_7381417681_13 : scan19 7381417681 13 = true := by decide +kernel
private theorem ok_7381417681_17 : scan19 7381417681 17 = true := by decide +kernel
private theorem ok_7381417681_18 : scan19 7381417681 18 = true := by decide +kernel
private theorem ok_7381417681 : scan restMasks prefixMod 7381417681 = true := by
  apply scan_of_t19 7381417681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7381417681_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7381417681_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7381417681_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7381417681_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7381417681_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7381417681_17
  · exact ok_7381417681_18
private theorem ok_7387822261_0 : scan19 7387822261 0 = true := by decide +kernel
private theorem ok_7387822261_2 : scan19 7387822261 2 = true := by decide +kernel
private theorem ok_7387822261_5 : scan19 7387822261 5 = true := by decide +kernel
private theorem ok_7387822261_9 : scan19 7387822261 9 = true := by decide +kernel
private theorem ok_7387822261_10 : scan19 7387822261 10 = true := by decide +kernel
private theorem ok_7387822261_11 : scan19 7387822261 11 = true := by decide +kernel
private theorem ok_7387822261_14 : scan19 7387822261 14 = true := by decide +kernel
private theorem ok_7387822261 : scan restMasks prefixMod 7387822261 = true := by
  apply scan_of_t19 7387822261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7387822261_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7387822261_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7387822261_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7387822261_9
  · exact ok_7387822261_10
  · exact ok_7387822261_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7387822261_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7429312801_1 : scan19 7429312801 1 = true := by decide +kernel
private theorem ok_7429312801_6 : scan19 7429312801 6 = true := by decide +kernel
private theorem ok_7429312801_8 : scan19 7429312801 8 = true := by decide +kernel
private theorem ok_7429312801_11 : scan19 7429312801 11 = true := by decide +kernel
private theorem ok_7429312801_15 : scan19 7429312801 15 = true := by decide +kernel
private theorem ok_7429312801_16 : scan19 7429312801 16 = true := by decide +kernel
private theorem ok_7429312801_17 : scan19 7429312801 17 = true := by decide +kernel
private theorem ok_7429312801 : scan restMasks prefixMod 7429312801 = true := by
  apply scan_of_t19 7429312801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7429312801_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7429312801_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7429312801_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7429312801_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7429312801_15
  · exact ok_7429312801_16
  · exact ok_7429312801_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7435717381_0 : scan19 7435717381 0 = true := by decide +kernel
private theorem ok_7435717381_3 : scan19 7435717381 3 = true := by decide +kernel
private theorem ok_7435717381_7 : scan19 7435717381 7 = true := by decide +kernel
private theorem ok_7435717381_8 : scan19 7435717381 8 = true := by decide +kernel
private theorem ok_7435717381_9 : scan19 7435717381 9 = true := by decide +kernel
private theorem ok_7435717381_12 : scan19 7435717381 12 = true := by decide +kernel
private theorem ok_7435717381_17 : scan19 7435717381 17 = true := by decide +kernel
private theorem ok_7435717381 : scan restMasks prefixMod 7435717381 = true := by
  apply scan_of_t19 7435717381
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7435717381_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7435717381_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7435717381_7
  · exact ok_7435717381_8
  · exact ok_7435717381_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7435717381_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7435717381_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7445463481_4 : scan19 7445463481 4 = true := by decide +kernel
private theorem ok_7445463481_6 : scan19 7445463481 6 = true := by decide +kernel
private theorem ok_7445463481_9 : scan19 7445463481 9 = true := by decide +kernel
private theorem ok_7445463481_13 : scan19 7445463481 13 = true := by decide +kernel
private theorem ok_7445463481_14 : scan19 7445463481 14 = true := by decide +kernel
private theorem ok_7445463481_15 : scan19 7445463481 15 = true := by decide +kernel
private theorem ok_7445463481_18 : scan19 7445463481 18 = true := by decide +kernel
private theorem ok_7445463481 : scan restMasks prefixMod 7445463481 = true := by
  apply scan_of_t19 7445463481
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7445463481_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7445463481_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7445463481_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7445463481_13
  · exact ok_7445463481_14
  · exact ok_7445463481_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7445463481_18
private theorem ok_7451868061_1 : scan19 7451868061 1 = true := by decide +kernel
private theorem ok_7451868061_5 : scan19 7451868061 5 = true := by decide +kernel
private theorem ok_7451868061_6 : scan19 7451868061 6 = true := by decide +kernel
private theorem ok_7451868061_7 : scan19 7451868061 7 = true := by decide +kernel
private theorem ok_7451868061_10 : scan19 7451868061 10 = true := by decide +kernel
private theorem ok_7451868061_15 : scan19 7451868061 15 = true := by decide +kernel
private theorem ok_7451868061_17 : scan19 7451868061 17 = true := by decide +kernel
private theorem ok_7451868061 : scan restMasks prefixMod 7451868061 = true := by
  apply scan_of_t19 7451868061
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7451868061_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7451868061_5
  · exact ok_7451868061_6
  · exact ok_7451868061_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7451868061_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7451868061_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7451868061_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7453538821_3 : scan19 7453538821 3 = true := by decide +kernel
private theorem ok_7453538821_5 : scan19 7453538821 5 = true := by decide +kernel
private theorem ok_7453538821_8 : scan19 7453538821 8 = true := by decide +kernel
private theorem ok_7453538821_12 : scan19 7453538821 12 = true := by decide +kernel
private theorem ok_7453538821_13 : scan19 7453538821 13 = true := by decide +kernel
private theorem ok_7453538821_14 : scan19 7453538821 14 = true := by decide +kernel
private theorem ok_7453538821_17 : scan19 7453538821 17 = true := by decide +kernel
private theorem ok_7453538821 : scan restMasks prefixMod 7453538821 = true := by
  apply scan_of_t19 7453538821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7453538821_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7453538821_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7453538821_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7453538821_12
  · exact ok_7453538821_13
  · exact ok_7453538821_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7453538821_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7460500321_0 : scan19 7460500321 0 = true := by decide +kernel
private theorem ok_7460500321_1 : scan19 7460500321 1 = true := by decide +kernel
private theorem ok_7460500321_2 : scan19 7460500321 2 = true := by decide +kernel
private theorem ok_7460500321_5 : scan19 7460500321 5 = true := by decide +kernel
private theorem ok_7460500321_10 : scan19 7460500321 10 = true := by decide +kernel
private theorem ok_7460500321_12 : scan19 7460500321 12 = true := by decide +kernel
private theorem ok_7460500321_15 : scan19 7460500321 15 = true := by decide +kernel
private theorem ok_7460500321 : scan restMasks prefixMod 7460500321 = true := by
  apply scan_of_t19 7460500321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7460500321_0
  · exact ok_7460500321_1
  · exact ok_7460500321_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7460500321_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7460500321_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7460500321_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7460500321_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]

def shardList18 : List ℕ := [7109083801,7125234481,7172294221,7202089441,7224366241,7248592261,7249984561,7259730661,7272539821,7280615161,7293424321,7294816621,7320434941,7332408721,7336585621,7365267001,7381417681,7387822261,7429312801,7435717381,7445463481,7451868061,7453538821,7460500321]
theorem shard18_ok : shardList18.all (scan restMasks prefixMod) = true := by
  simp only [shardList18, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_7109083801, ok_7125234481, ok_7172294221, ok_7202089441, ok_7224366241, ok_7248592261, ok_7249984561, ok_7259730661, ok_7272539821, ok_7280615161, ok_7293424321, ok_7294816621, ok_7320434941, ok_7332408721, ok_7336585621, ok_7365267001, ok_7381417681, ok_7387822261, ok_7429312801, ok_7435717381, ok_7445463481, ok_7451868061, ok_7453538821, ok_7460500321⟩

end SierpinskiBitmapRange19
