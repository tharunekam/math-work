import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard19 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_7522318441_3 : scan19 7522318441 3 = true := by decide +kernel
private theorem ok_7522318441_5 : scan19 7522318441 5 = true := by decide +kernel
private theorem ok_7522318441_8 : scan19 7522318441 8 = true := by decide +kernel
private theorem ok_7522318441_12 : scan19 7522318441 12 = true := by decide +kernel
private theorem ok_7522318441_13 : scan19 7522318441 13 = true := by decide +kernel
private theorem ok_7522318441_14 : scan19 7522318441 14 = true := by decide +kernel
private theorem ok_7522318441_17 : scan19 7522318441 17 = true := by decide +kernel
private theorem ok_7522318441 : scan restMasks prefixMod 7522318441 = true := by
  apply scan_of_t19 7522318441
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7522318441_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7522318441_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7522318441_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7522318441_12
  · exact ok_7522318441_13
  · exact ok_7522318441_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7522318441_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7592768821_0 : scan19 7592768821 0 = true := by decide +kernel
private theorem ok_7592768821_1 : scan19 7592768821 1 = true := by decide +kernel
private theorem ok_7592768821_2 : scan19 7592768821 2 = true := by decide +kernel
private theorem ok_7592768821_5 : scan19 7592768821 5 = true := by decide +kernel
private theorem ok_7592768821_10 : scan19 7592768821 10 = true := by decide +kernel
private theorem ok_7592768821_12 : scan19 7592768821 12 = true := by decide +kernel
private theorem ok_7592768821_15 : scan19 7592768821 15 = true := by decide +kernel
private theorem ok_7592768821 : scan restMasks prefixMod 7592768821 = true := by
  apply scan_of_t19 7592768821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7592768821_0
  · exact ok_7592768821_1
  · exact ok_7592768821_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7592768821_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7592768821_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7592768821_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7592768821_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7594996501_3 : scan19 7594996501 3 = true := by decide +kernel
private theorem ok_7594996501_4 : scan19 7594996501 4 = true := by decide +kernel
private theorem ok_7594996501_5 : scan19 7594996501 5 = true := by decide +kernel
private theorem ok_7594996501_8 : scan19 7594996501 8 = true := by decide +kernel
private theorem ok_7594996501_13 : scan19 7594996501 13 = true := by decide +kernel
private theorem ok_7594996501_15 : scan19 7594996501 15 = true := by decide +kernel
private theorem ok_7594996501_18 : scan19 7594996501 18 = true := by decide +kernel
private theorem ok_7594996501 : scan restMasks prefixMod 7594996501 = true := by
  apply scan_of_t19 7594996501
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7594996501_3
  · exact ok_7594996501_4
  · exact ok_7594996501_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7594996501_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7594996501_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7594996501_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7594996501_18
private theorem ok_7595831881_2 : scan19 7595831881 2 = true := by decide +kernel
private theorem ok_7595831881_7 : scan19 7595831881 7 = true := by decide +kernel
private theorem ok_7595831881_9 : scan19 7595831881 9 = true := by decide +kernel
private theorem ok_7595831881_12 : scan19 7595831881 12 = true := by decide +kernel
private theorem ok_7595831881_16 : scan19 7595831881 16 = true := by decide +kernel
private theorem ok_7595831881_17 : scan19 7595831881 17 = true := by decide +kernel
private theorem ok_7595831881_18 : scan19 7595831881 18 = true := by decide +kernel
private theorem ok_7595831881 : scan restMasks prefixMod 7595831881 = true := by
  apply scan_of_t19 7595831881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7595831881_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7595831881_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7595831881_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7595831881_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7595831881_16
  · exact ok_7595831881_17
  · exact ok_7595831881_18
private theorem ok_7611982561_0 : scan19 7611982561 0 = true := by decide +kernel
private theorem ok_7611982561_5 : scan19 7611982561 5 = true := by decide +kernel
private theorem ok_7611982561_7 : scan19 7611982561 7 = true := by decide +kernel
private theorem ok_7611982561_10 : scan19 7611982561 10 = true := by decide +kernel
private theorem ok_7611982561_14 : scan19 7611982561 14 = true := by decide +kernel
private theorem ok_7611982561_15 : scan19 7611982561 15 = true := by decide +kernel
private theorem ok_7611982561_16 : scan19 7611982561 16 = true := by decide +kernel
private theorem ok_7611982561 : scan restMasks prefixMod 7611982561 = true := by
  apply scan_of_t19 7611982561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7611982561_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7611982561_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7611982561_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7611982561_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7611982561_14
  · exact ok_7611982561_15
  · exact ok_7611982561_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7627854781_0 : scan19 7627854781 0 = true := by decide +kernel
private theorem ok_7627854781_5 : scan19 7627854781 5 = true := by decide +kernel
private theorem ok_7627854781_7 : scan19 7627854781 7 = true := by decide +kernel
private theorem ok_7627854781_10 : scan19 7627854781 10 = true := by decide +kernel
private theorem ok_7627854781_14 : scan19 7627854781 14 = true := by decide +kernel
private theorem ok_7627854781_15 : scan19 7627854781 15 = true := by decide +kernel
private theorem ok_7627854781_16 : scan19 7627854781 16 = true := by decide +kernel
private theorem ok_7627854781 : scan restMasks prefixMod 7627854781 = true := by
  apply scan_of_t19 7627854781
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7627854781_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7627854781_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7627854781_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7627854781_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7627854781_14
  · exact ok_7627854781_15
  · exact ok_7627854781_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7639271641_1 : scan19 7639271641 1 = true := by decide +kernel
private theorem ok_7639271641_4 : scan19 7639271641 4 = true := by decide +kernel
private theorem ok_7639271641_8 : scan19 7639271641 8 = true := by decide +kernel
private theorem ok_7639271641_9 : scan19 7639271641 9 = true := by decide +kernel
private theorem ok_7639271641_10 : scan19 7639271641 10 = true := by decide +kernel
private theorem ok_7639271641_13 : scan19 7639271641 13 = true := by decide +kernel
private theorem ok_7639271641_18 : scan19 7639271641 18 = true := by decide +kernel
private theorem ok_7639271641 : scan restMasks prefixMod 7639271641 = true := by
  apply scan_of_t19 7639271641
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7639271641_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7639271641_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7639271641_8
  · exact ok_7639271641_9
  · exact ok_7639271641_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7639271641_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7639271641_18
private theorem ok_7639828561_0 : scan19 7639828561 0 = true := by decide +kernel
private theorem ok_7639828561_4 : scan19 7639828561 4 = true := by decide +kernel
private theorem ok_7639828561_5 : scan19 7639828561 5 = true := by decide +kernel
private theorem ok_7639828561_6 : scan19 7639828561 6 = true := by decide +kernel
private theorem ok_7639828561_9 : scan19 7639828561 9 = true := by decide +kernel
private theorem ok_7639828561_14 : scan19 7639828561 14 = true := by decide +kernel
private theorem ok_7639828561_16 : scan19 7639828561 16 = true := by decide +kernel
private theorem ok_7639828561 : scan restMasks prefixMod 7639828561 = true := by
  apply scan_of_t19 7639828561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7639828561_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7639828561_4
  · exact ok_7639828561_5
  · exact ok_7639828561_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7639828561_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7639828561_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7639828561_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7640663941_0 : scan19 7640663941 0 = true := by decide +kernel
private theorem ok_7640663941_3 : scan19 7640663941 3 = true := by decide +kernel
private theorem ok_7640663941_8 : scan19 7640663941 8 = true := by decide +kernel
private theorem ok_7640663941_10 : scan19 7640663941 10 = true := by decide +kernel
private theorem ok_7640663941_13 : scan19 7640663941 13 = true := by decide +kernel
private theorem ok_7640663941_17 : scan19 7640663941 17 = true := by decide +kernel
private theorem ok_7640663941_18 : scan19 7640663941 18 = true := by decide +kernel
private theorem ok_7640663941 : scan restMasks prefixMod 7640663941 = true := by
  apply scan_of_t19 7640663941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7640663941_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7640663941_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7640663941_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7640663941_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7640663941_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7640663941_17
  · exact ok_7640663941_18
private theorem ok_7652080801_2 : scan19 7652080801 2 = true := by decide +kernel
private theorem ok_7652080801_4 : scan19 7652080801 4 = true := by decide +kernel
private theorem ok_7652080801_7 : scan19 7652080801 7 = true := by decide +kernel
private theorem ok_7652080801_11 : scan19 7652080801 11 = true := by decide +kernel
private theorem ok_7652080801_12 : scan19 7652080801 12 = true := by decide +kernel
private theorem ok_7652080801_13 : scan19 7652080801 13 = true := by decide +kernel
private theorem ok_7652080801_16 : scan19 7652080801 16 = true := by decide +kernel
private theorem ok_7652080801 : scan restMasks prefixMod 7652080801 = true := by
  apply scan_of_t19 7652080801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7652080801_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7652080801_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7652080801_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7652080801_11
  · exact ok_7652080801_12
  · exact ok_7652080801_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7652080801_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7656814621_1 : scan19 7656814621 1 = true := by decide +kernel
private theorem ok_7656814621_6 : scan19 7656814621 6 = true := by decide +kernel
private theorem ok_7656814621_8 : scan19 7656814621 8 = true := by decide +kernel
private theorem ok_7656814621_11 : scan19 7656814621 11 = true := by decide +kernel
private theorem ok_7656814621_15 : scan19 7656814621 15 = true := by decide +kernel
private theorem ok_7656814621_16 : scan19 7656814621 16 = true := by decide +kernel
private theorem ok_7656814621_17 : scan19 7656814621 17 = true := by decide +kernel
private theorem ok_7656814621 : scan restMasks prefixMod 7656814621 = true := by
  apply scan_of_t19 7656814621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7656814621_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7656814621_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7656814621_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7656814621_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7656814621_15
  · exact ok_7656814621_16
  · exact ok_7656814621_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7716683521_3 : scan19 7716683521 3 = true := by decide +kernel
private theorem ok_7716683521_4 : scan19 7716683521 4 = true := by decide +kernel
private theorem ok_7716683521_5 : scan19 7716683521 5 = true := by decide +kernel
private theorem ok_7716683521_8 : scan19 7716683521 8 = true := by decide +kernel
private theorem ok_7716683521_13 : scan19 7716683521 13 = true := by decide +kernel
private theorem ok_7716683521_15 : scan19 7716683521 15 = true := by decide +kernel
private theorem ok_7716683521_18 : scan19 7716683521 18 = true := by decide +kernel
private theorem ok_7716683521 : scan restMasks prefixMod 7716683521 = true := by
  apply scan_of_t19 7716683521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7716683521_3
  · exact ok_7716683521_4
  · exact ok_7716683521_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7716683521_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7716683521_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7716683521_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7716683521_18
private theorem ok_7752883321_0 : scan19 7752883321 0 = true := by decide +kernel
private theorem ok_7752883321_2 : scan19 7752883321 2 = true := by decide +kernel
private theorem ok_7752883321_5 : scan19 7752883321 5 = true := by decide +kernel
private theorem ok_7752883321_9 : scan19 7752883321 9 = true := by decide +kernel
private theorem ok_7752883321_10 : scan19 7752883321 10 = true := by decide +kernel
private theorem ok_7752883321_11 : scan19 7752883321 11 = true := by decide +kernel
private theorem ok_7752883321_14 : scan19 7752883321 14 = true := by decide +kernel
private theorem ok_7752883321 : scan restMasks prefixMod 7752883321 = true := by
  apply scan_of_t19 7752883321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7752883321_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7752883321_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7752883321_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7752883321_9
  · exact ok_7752883321_10
  · exact ok_7752883321_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7752883321_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7780729321_0 : scan19 7780729321 0 = true := by decide +kernel
private theorem ok_7780729321_1 : scan19 7780729321 1 = true := by decide +kernel
private theorem ok_7780729321_4 : scan19 7780729321 4 = true := by decide +kernel
private theorem ok_7780729321_9 : scan19 7780729321 9 = true := by decide +kernel
private theorem ok_7780729321_11 : scan19 7780729321 11 = true := by decide +kernel
private theorem ok_7780729321_14 : scan19 7780729321 14 = true := by decide +kernel
private theorem ok_7780729321_18 : scan19 7780729321 18 = true := by decide +kernel
private theorem ok_7780729321 : scan restMasks prefixMod 7780729321 = true := by
  apply scan_of_t19 7780729321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7780729321_0
  · exact ok_7780729321_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7780729321_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7780729321_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7780729321_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7780729321_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7780729321_18
private theorem ok_7786576981_0 : scan19 7786576981 0 = true := by decide +kernel
private theorem ok_7786576981_5 : scan19 7786576981 5 = true := by decide +kernel
private theorem ok_7786576981_7 : scan19 7786576981 7 = true := by decide +kernel
private theorem ok_7786576981_10 : scan19 7786576981 10 = true := by decide +kernel
private theorem ok_7786576981_14 : scan19 7786576981 14 = true := by decide +kernel
private theorem ok_7786576981_15 : scan19 7786576981 15 = true := by decide +kernel
private theorem ok_7786576981_16 : scan19 7786576981 16 = true := by decide +kernel
private theorem ok_7786576981 : scan restMasks prefixMod 7786576981 = true := by
  apply scan_of_t19 7786576981
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7786576981_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7786576981_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7786576981_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7786576981_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7786576981_14
  · exact ok_7786576981_15
  · exact ok_7786576981_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7797715381_1 : scan19 7797715381 1 = true := by decide +kernel
private theorem ok_7797715381_3 : scan19 7797715381 3 = true := by decide +kernel
private theorem ok_7797715381_6 : scan19 7797715381 6 = true := by decide +kernel
private theorem ok_7797715381_10 : scan19 7797715381 10 = true := by decide +kernel
private theorem ok_7797715381_11 : scan19 7797715381 11 = true := by decide +kernel
private theorem ok_7797715381_12 : scan19 7797715381 12 = true := by decide +kernel
private theorem ok_7797715381_15 : scan19 7797715381 15 = true := by decide +kernel
private theorem ok_7797715381 : scan restMasks prefixMod 7797715381 = true := by
  apply scan_of_t19 7797715381
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7797715381_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7797715381_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7797715381_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7797715381_10
  · exact ok_7797715381_11
  · exact ok_7797715381_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7797715381_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7800778441_0 : scan19 7800778441 0 = true := by decide +kernel
private theorem ok_7800778441_3 : scan19 7800778441 3 = true := by decide +kernel
private theorem ok_7800778441_7 : scan19 7800778441 7 = true := by decide +kernel
private theorem ok_7800778441_8 : scan19 7800778441 8 = true := by decide +kernel
private theorem ok_7800778441_9 : scan19 7800778441 9 = true := by decide +kernel
private theorem ok_7800778441_12 : scan19 7800778441 12 = true := by decide +kernel
private theorem ok_7800778441_17 : scan19 7800778441 17 = true := by decide +kernel
private theorem ok_7800778441 : scan restMasks prefixMod 7800778441 = true := by
  apply scan_of_t19 7800778441
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7800778441_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7800778441_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7800778441_7
  · exact ok_7800778441_8
  · exact ok_7800778441_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7800778441_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7800778441_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7823333701_2 : scan19 7823333701 2 = true := by decide +kernel
private theorem ok_7823333701_7 : scan19 7823333701 7 = true := by decide +kernel
private theorem ok_7823333701_9 : scan19 7823333701 9 = true := by decide +kernel
private theorem ok_7823333701_12 : scan19 7823333701 12 = true := by decide +kernel
private theorem ok_7823333701_16 : scan19 7823333701 16 = true := by decide +kernel
private theorem ok_7823333701_17 : scan19 7823333701 17 = true := by decide +kernel
private theorem ok_7823333701_18 : scan19 7823333701 18 = true := by decide +kernel
private theorem ok_7823333701 : scan restMasks prefixMod 7823333701 = true := by
  apply scan_of_t19 7823333701
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7823333701_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7823333701_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7823333701_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7823333701_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7823333701_16
  · exact ok_7823333701_17
  · exact ok_7823333701_18
private theorem ok_7831409041_1 : scan19 7831409041 1 = true := by decide +kernel
private theorem ok_7831409041_6 : scan19 7831409041 6 = true := by decide +kernel
private theorem ok_7831409041_8 : scan19 7831409041 8 = true := by decide +kernel
private theorem ok_7831409041_11 : scan19 7831409041 11 = true := by decide +kernel
private theorem ok_7831409041_15 : scan19 7831409041 15 = true := by decide +kernel
private theorem ok_7831409041_16 : scan19 7831409041 16 = true := by decide +kernel
private theorem ok_7831409041_17 : scan19 7831409041 17 = true := by decide +kernel
private theorem ok_7831409041 : scan restMasks prefixMod 7831409041 = true := by
  apply scan_of_t19 7831409041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7831409041_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7831409041_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7831409041_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7831409041_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7831409041_15
  · exact ok_7831409041_16
  · exact ok_7831409041_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7868165761_0 : scan19 7868165761 0 = true := by decide +kernel
private theorem ok_7868165761_3 : scan19 7868165761 3 = true := by decide +kernel
private theorem ok_7868165761_8 : scan19 7868165761 8 = true := by decide +kernel
private theorem ok_7868165761_10 : scan19 7868165761 10 = true := by decide +kernel
private theorem ok_7868165761_13 : scan19 7868165761 13 = true := by decide +kernel
private theorem ok_7868165761_17 : scan19 7868165761 17 = true := by decide +kernel
private theorem ok_7868165761_18 : scan19 7868165761 18 = true := by decide +kernel
private theorem ok_7868165761 : scan restMasks prefixMod 7868165761 = true := by
  apply scan_of_t19 7868165761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_7868165761_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7868165761_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7868165761_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7868165761_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7868165761_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7868165761_17
  · exact ok_7868165761_18
private theorem ok_7870393441_1 : scan19 7870393441 1 = true := by decide +kernel
private theorem ok_7870393441_2 : scan19 7870393441 2 = true := by decide +kernel
private theorem ok_7870393441_3 : scan19 7870393441 3 = true := by decide +kernel
private theorem ok_7870393441_6 : scan19 7870393441 6 = true := by decide +kernel
private theorem ok_7870393441_11 : scan19 7870393441 11 = true := by decide +kernel
private theorem ok_7870393441_13 : scan19 7870393441 13 = true := by decide +kernel
private theorem ok_7870393441_16 : scan19 7870393441 16 = true := by decide +kernel
private theorem ok_7870393441 : scan restMasks prefixMod 7870393441 = true := by
  apply scan_of_t19 7870393441
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7870393441_1
  · exact ok_7870393441_2
  · exact ok_7870393441_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7870393441_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7870393441_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7870393441_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7870393441_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7915225501_2 : scan19 7915225501 2 = true := by decide +kernel
private theorem ok_7915225501_3 : scan19 7915225501 3 = true := by decide +kernel
private theorem ok_7915225501_4 : scan19 7915225501 4 = true := by decide +kernel
private theorem ok_7915225501_7 : scan19 7915225501 7 = true := by decide +kernel
private theorem ok_7915225501_12 : scan19 7915225501 12 = true := by decide +kernel
private theorem ok_7915225501_14 : scan19 7915225501 14 = true := by decide +kernel
private theorem ok_7915225501_17 : scan19 7915225501 17 = true := by decide +kernel
private theorem ok_7915225501 : scan restMasks prefixMod 7915225501 = true := by
  apply scan_of_t19 7915225501
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7915225501_2
  · exact ok_7915225501_3
  · exact ok_7915225501_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7915225501_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7915225501_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7915225501_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7915225501_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7938616141_1 : scan19 7938616141 1 = true := by decide +kernel
private theorem ok_7938616141_5 : scan19 7938616141 5 = true := by decide +kernel
private theorem ok_7938616141_6 : scan19 7938616141 6 = true := by decide +kernel
private theorem ok_7938616141_7 : scan19 7938616141 7 = true := by decide +kernel
private theorem ok_7938616141_10 : scan19 7938616141 10 = true := by decide +kernel
private theorem ok_7938616141_15 : scan19 7938616141 15 = true := by decide +kernel
private theorem ok_7938616141_17 : scan19 7938616141 17 = true := by decide +kernel
private theorem ok_7938616141 : scan restMasks prefixMod 7938616141 = true := by
  apply scan_of_t19 7938616141
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7938616141_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7938616141_5
  · exact ok_7938616141_6
  · exact ok_7938616141_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7938616141_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7938616141_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7938616141_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_7972309801_1 : scan19 7972309801 1 = true := by decide +kernel
private theorem ok_7972309801_3 : scan19 7972309801 3 = true := by decide +kernel
private theorem ok_7972309801_6 : scan19 7972309801 6 = true := by decide +kernel
private theorem ok_7972309801_10 : scan19 7972309801 10 = true := by decide +kernel
private theorem ok_7972309801_11 : scan19 7972309801 11 = true := by decide +kernel
private theorem ok_7972309801_12 : scan19 7972309801 12 = true := by decide +kernel
private theorem ok_7972309801_15 : scan19 7972309801 15 = true := by decide +kernel
private theorem ok_7972309801 : scan restMasks prefixMod 7972309801 = true := by
  apply scan_of_t19 7972309801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7972309801_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7972309801_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7972309801_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7972309801_10
  · exact ok_7972309801_11
  · exact ok_7972309801_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_7972309801_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]

def shardList19 : List ℕ := [7522318441,7592768821,7594996501,7595831881,7611982561,7627854781,7639271641,7639828561,7640663941,7652080801,7656814621,7716683521,7752883321,7780729321,7786576981,7797715381,7800778441,7823333701,7831409041,7868165761,7870393441,7915225501,7938616141,7972309801]
theorem shard19_ok : shardList19.all (scan restMasks prefixMod) = true := by
  simp only [shardList19, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_7522318441, ok_7592768821, ok_7594996501, ok_7595831881, ok_7611982561, ok_7627854781, ok_7639271641, ok_7639828561, ok_7640663941, ok_7652080801, ok_7656814621, ok_7716683521, ok_7752883321, ok_7780729321, ok_7786576981, ok_7797715381, ok_7800778441, ok_7823333701, ok_7831409041, ok_7868165761, ok_7870393441, ok_7915225501, ok_7938616141, ok_7972309801⟩

end SierpinskiBitmapRange19
