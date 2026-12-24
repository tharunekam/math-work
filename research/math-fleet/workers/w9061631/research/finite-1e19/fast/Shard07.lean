import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard07 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_2766778561_2 : scan19 2766778561 2 = true := by decide +kernel
private theorem ok_2766778561_6 : scan19 2766778561 6 = true := by decide +kernel
private theorem ok_2766778561_7 : scan19 2766778561 7 = true := by decide +kernel
private theorem ok_2766778561_8 : scan19 2766778561 8 = true := by decide +kernel
private theorem ok_2766778561_11 : scan19 2766778561 11 = true := by decide +kernel
private theorem ok_2766778561_16 : scan19 2766778561 16 = true := by decide +kernel
private theorem ok_2766778561_18 : scan19 2766778561 18 = true := by decide +kernel
private theorem ok_2766778561 : scan restMasks prefixMod 2766778561 = true := by
  apply scan_of_t19 2766778561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2766778561_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2766778561_6
  · exact ok_2766778561_7
  · exact ok_2766778561_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2766778561_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2766778561_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2766778561_18
private theorem ok_2771790841_1 : scan19 2771790841 1 = true := by decide +kernel
private theorem ok_2771790841_4 : scan19 2771790841 4 = true := by decide +kernel
private theorem ok_2771790841_8 : scan19 2771790841 8 = true := by decide +kernel
private theorem ok_2771790841_9 : scan19 2771790841 9 = true := by decide +kernel
private theorem ok_2771790841_10 : scan19 2771790841 10 = true := by decide +kernel
private theorem ok_2771790841_13 : scan19 2771790841 13 = true := by decide +kernel
private theorem ok_2771790841_18 : scan19 2771790841 18 = true := by decide +kernel
private theorem ok_2771790841 : scan restMasks prefixMod 2771790841 = true := by
  apply scan_of_t19 2771790841
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2771790841_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2771790841_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2771790841_8
  · exact ok_2771790841_9
  · exact ok_2771790841_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2771790841_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2771790841_18
private theorem ok_2811610621_0 : scan19 2811610621 0 = true := by decide +kernel
private theorem ok_2811610621_3 : scan19 2811610621 3 = true := by decide +kernel
private theorem ok_2811610621_7 : scan19 2811610621 7 = true := by decide +kernel
private theorem ok_2811610621_8 : scan19 2811610621 8 = true := by decide +kernel
private theorem ok_2811610621_9 : scan19 2811610621 9 = true := by decide +kernel
private theorem ok_2811610621_12 : scan19 2811610621 12 = true := by decide +kernel
private theorem ok_2811610621_17 : scan19 2811610621 17 = true := by decide +kernel
private theorem ok_2811610621 : scan restMasks prefixMod 2811610621 = true := by
  apply scan_of_t19 2811610621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2811610621_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2811610621_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2811610621_7
  · exact ok_2811610621_8
  · exact ok_2811610621_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2811610621_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2811610621_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2816622901_0 : scan19 2816622901 0 = true := by decide +kernel
private theorem ok_2816622901_2 : scan19 2816622901 2 = true := by decide +kernel
private theorem ok_2816622901_5 : scan19 2816622901 5 = true := by decide +kernel
private theorem ok_2816622901_9 : scan19 2816622901 9 = true := by decide +kernel
private theorem ok_2816622901_10 : scan19 2816622901 10 = true := by decide +kernel
private theorem ok_2816622901_11 : scan19 2816622901 11 = true := by decide +kernel
private theorem ok_2816622901_14 : scan19 2816622901 14 = true := by decide +kernel
private theorem ok_2816622901 : scan restMasks prefixMod 2816622901 = true := by
  apply scan_of_t19 2816622901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2816622901_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2816622901_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2816622901_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2816622901_9
  · exact ok_2816622901_10
  · exact ok_2816622901_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2816622901_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2853379621_2 : scan19 2853379621 2 = true := by decide +kernel
private theorem ok_2853379621_4 : scan19 2853379621 4 = true := by decide +kernel
private theorem ok_2853379621_7 : scan19 2853379621 7 = true := by decide +kernel
private theorem ok_2853379621_11 : scan19 2853379621 11 = true := by decide +kernel
private theorem ok_2853379621_12 : scan19 2853379621 12 = true := by decide +kernel
private theorem ok_2853379621_13 : scan19 2853379621 13 = true := by decide +kernel
private theorem ok_2853379621_16 : scan19 2853379621 16 = true := by decide +kernel
private theorem ok_2853379621 : scan restMasks prefixMod 2853379621 = true := by
  apply scan_of_t19 2853379621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2853379621_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2853379621_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2853379621_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2853379621_11
  · exact ok_2853379621_12
  · exact ok_2853379621_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2853379621_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2855607301_0 : scan19 2855607301 0 = true := by decide +kernel
private theorem ok_2855607301_5 : scan19 2855607301 5 = true := by decide +kernel
private theorem ok_2855607301_7 : scan19 2855607301 7 = true := by decide +kernel
private theorem ok_2855607301_10 : scan19 2855607301 10 = true := by decide +kernel
private theorem ok_2855607301_14 : scan19 2855607301 14 = true := by decide +kernel
private theorem ok_2855607301_15 : scan19 2855607301 15 = true := by decide +kernel
private theorem ok_2855607301_16 : scan19 2855607301 16 = true := by decide +kernel
private theorem ok_2855607301 : scan restMasks prefixMod 2855607301 = true := by
  apply scan_of_t19 2855607301
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2855607301_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2855607301_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2855607301_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2855607301_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2855607301_14
  · exact ok_2855607301_15
  · exact ok_2855607301_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2887073281_2 : scan19 2887073281 2 = true := by decide +kernel
private theorem ok_2887073281_7 : scan19 2887073281 7 = true := by decide +kernel
private theorem ok_2887073281_9 : scan19 2887073281 9 = true := by decide +kernel
private theorem ok_2887073281_12 : scan19 2887073281 12 = true := by decide +kernel
private theorem ok_2887073281_16 : scan19 2887073281 16 = true := by decide +kernel
private theorem ok_2887073281_17 : scan19 2887073281 17 = true := by decide +kernel
private theorem ok_2887073281_18 : scan19 2887073281 18 = true := by decide +kernel
private theorem ok_2887073281 : scan restMasks prefixMod 2887073281 = true := by
  apply scan_of_t19 2887073281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2887073281_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2887073281_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2887073281_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2887073281_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2887073281_16
  · exact ok_2887073281_17
  · exact ok_2887073281_18
private theorem ok_2900439361_1 : scan19 2900439361 1 = true := by decide +kernel
private theorem ok_2900439361_6 : scan19 2900439361 6 = true := by decide +kernel
private theorem ok_2900439361_8 : scan19 2900439361 8 = true := by decide +kernel
private theorem ok_2900439361_11 : scan19 2900439361 11 = true := by decide +kernel
private theorem ok_2900439361_15 : scan19 2900439361 15 = true := by decide +kernel
private theorem ok_2900439361_16 : scan19 2900439361 16 = true := by decide +kernel
private theorem ok_2900439361_17 : scan19 2900439361 17 = true := by decide +kernel
private theorem ok_2900439361 : scan restMasks prefixMod 2900439361 = true := by
  apply scan_of_t19 2900439361
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2900439361_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2900439361_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2900439361_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2900439361_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2900439361_15
  · exact ok_2900439361_16
  · exact ok_2900439361_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2914083901_3 : scan19 2914083901 3 = true := by decide +kernel
private theorem ok_2914083901_5 : scan19 2914083901 5 = true := by decide +kernel
private theorem ok_2914083901_8 : scan19 2914083901 8 = true := by decide +kernel
private theorem ok_2914083901_12 : scan19 2914083901 12 = true := by decide +kernel
private theorem ok_2914083901_13 : scan19 2914083901 13 = true := by decide +kernel
private theorem ok_2914083901_14 : scan19 2914083901 14 = true := by decide +kernel
private theorem ok_2914083901_17 : scan19 2914083901 17 = true := by decide +kernel
private theorem ok_2914083901 : scan restMasks prefixMod 2914083901 = true := by
  apply scan_of_t19 2914083901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2914083901_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2914083901_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2914083901_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2914083901_12
  · exact ok_2914083901_13
  · exact ok_2914083901_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2914083901_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2926057681_2 : scan19 2926057681 2 = true := by decide +kernel
private theorem ok_2926057681_3 : scan19 2926057681 3 = true := by decide +kernel
private theorem ok_2926057681_4 : scan19 2926057681 4 = true := by decide +kernel
private theorem ok_2926057681_7 : scan19 2926057681 7 = true := by decide +kernel
private theorem ok_2926057681_12 : scan19 2926057681 12 = true := by decide +kernel
private theorem ok_2926057681_14 : scan19 2926057681 14 = true := by decide +kernel
private theorem ok_2926057681_17 : scan19 2926057681 17 = true := by decide +kernel
private theorem ok_2926057681 : scan restMasks prefixMod 2926057681 = true := by
  apply scan_of_t19 2926057681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2926057681_2
  · exact ok_2926057681_3
  · exact ok_2926057681_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2926057681_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2926057681_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2926057681_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2926057681_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2930234581_1 : scan19 2930234581 1 = true := by decide +kernel
private theorem ok_2930234581_3 : scan19 2930234581 3 = true := by decide +kernel
private theorem ok_2930234581_6 : scan19 2930234581 6 = true := by decide +kernel
private theorem ok_2930234581_10 : scan19 2930234581 10 = true := by decide +kernel
private theorem ok_2930234581_11 : scan19 2930234581 11 = true := by decide +kernel
private theorem ok_2930234581_12 : scan19 2930234581 12 = true := by decide +kernel
private theorem ok_2930234581_15 : scan19 2930234581 15 = true := by decide +kernel
private theorem ok_2930234581 : scan restMasks prefixMod 2930234581 = true := by
  apply scan_of_t19 2930234581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2930234581_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2930234581_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2930234581_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2930234581_10
  · exact ok_2930234581_11
  · exact ok_2930234581_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2930234581_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2957523661_0 : scan19 2957523661 0 = true := by decide +kernel
private theorem ok_2957523661_4 : scan19 2957523661 4 = true := by decide +kernel
private theorem ok_2957523661_5 : scan19 2957523661 5 = true := by decide +kernel
private theorem ok_2957523661_6 : scan19 2957523661 6 = true := by decide +kernel
private theorem ok_2957523661_9 : scan19 2957523661 9 = true := by decide +kernel
private theorem ok_2957523661_14 : scan19 2957523661 14 = true := by decide +kernel
private theorem ok_2957523661_16 : scan19 2957523661 16 = true := by decide +kernel
private theorem ok_2957523661 : scan restMasks prefixMod 2957523661 = true := by
  apply scan_of_t19 2957523661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2957523661_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2957523661_4
  · exact ok_2957523661_5
  · exact ok_2957523661_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2957523661_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2957523661_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2957523661_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2978129701_1 : scan19 2978129701 1 = true := by decide +kernel
private theorem ok_2978129701_4 : scan19 2978129701 4 = true := by decide +kernel
private theorem ok_2978129701_8 : scan19 2978129701 8 = true := by decide +kernel
private theorem ok_2978129701_9 : scan19 2978129701 9 = true := by decide +kernel
private theorem ok_2978129701_10 : scan19 2978129701 10 = true := by decide +kernel
private theorem ok_2978129701_13 : scan19 2978129701 13 = true := by decide +kernel
private theorem ok_2978129701_18 : scan19 2978129701 18 = true := by decide +kernel
private theorem ok_2978129701 : scan restMasks prefixMod 2978129701 = true := by
  apply scan_of_t19 2978129701
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2978129701_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2978129701_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2978129701_8
  · exact ok_2978129701_9
  · exact ok_2978129701_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2978129701_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2978129701_18
private theorem ok_2994280381_2 : scan19 2994280381 2 = true := by decide +kernel
private theorem ok_2994280381_6 : scan19 2994280381 6 = true := by decide +kernel
private theorem ok_2994280381_7 : scan19 2994280381 7 = true := by decide +kernel
private theorem ok_2994280381_8 : scan19 2994280381 8 = true := by decide +kernel
private theorem ok_2994280381_11 : scan19 2994280381 11 = true := by decide +kernel
private theorem ok_2994280381_16 : scan19 2994280381 16 = true := by decide +kernel
private theorem ok_2994280381_18 : scan19 2994280381 18 = true := by decide +kernel
private theorem ok_2994280381 : scan restMasks prefixMod 2994280381 = true := by
  apply scan_of_t19 2994280381
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2994280381_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2994280381_6
  · exact ok_2994280381_7
  · exact ok_2994280381_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2994280381_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2994280381_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2994280381_18
private theorem ok_3021569461_0 : scan19 3021569461 0 = true := by decide +kernel
private theorem ok_3021569461_1 : scan19 3021569461 1 = true := by decide +kernel
private theorem ok_3021569461_2 : scan19 3021569461 2 = true := by decide +kernel
private theorem ok_3021569461_5 : scan19 3021569461 5 = true := by decide +kernel
private theorem ok_3021569461_10 : scan19 3021569461 10 = true := by decide +kernel
private theorem ok_3021569461_12 : scan19 3021569461 12 = true := by decide +kernel
private theorem ok_3021569461_15 : scan19 3021569461 15 = true := by decide +kernel
private theorem ok_3021569461 : scan restMasks prefixMod 3021569461 = true := by
  apply scan_of_t19 3021569461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3021569461_0
  · exact ok_3021569461_1
  · exact ok_3021569461_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3021569461_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3021569461_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3021569461_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3021569461_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3022961761_0 : scan19 3022961761 0 = true := by decide +kernel
private theorem ok_3022961761_2 : scan19 3022961761 2 = true := by decide +kernel
private theorem ok_3022961761_5 : scan19 3022961761 5 = true := by decide +kernel
private theorem ok_3022961761_9 : scan19 3022961761 9 = true := by decide +kernel
private theorem ok_3022961761_10 : scan19 3022961761 10 = true := by decide +kernel
private theorem ok_3022961761_11 : scan19 3022961761 11 = true := by decide +kernel
private theorem ok_3022961761_14 : scan19 3022961761 14 = true := by decide +kernel
private theorem ok_3022961761 : scan restMasks prefixMod 3022961761 = true := by
  apply scan_of_t19 3022961761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3022961761_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3022961761_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3022961761_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3022961761_9
  · exact ok_3022961761_10
  · exact ok_3022961761_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3022961761_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3039112441_0 : scan19 3039112441 0 = true := by decide +kernel
private theorem ok_3039112441_3 : scan19 3039112441 3 = true := by decide +kernel
private theorem ok_3039112441_7 : scan19 3039112441 7 = true := by decide +kernel
private theorem ok_3039112441_8 : scan19 3039112441 8 = true := by decide +kernel
private theorem ok_3039112441_9 : scan19 3039112441 9 = true := by decide +kernel
private theorem ok_3039112441_12 : scan19 3039112441 12 = true := by decide +kernel
private theorem ok_3039112441_17 : scan19 3039112441 17 = true := by decide +kernel
private theorem ok_3039112441 : scan restMasks prefixMod 3039112441 = true := by
  apply scan_of_t19 3039112441
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3039112441_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3039112441_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3039112441_7
  · exact ok_3039112441_8
  · exact ok_3039112441_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3039112441_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3039112441_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3041340121_1 : scan19 3041340121 1 = true := by decide +kernel
private theorem ok_3041340121_3 : scan19 3041340121 3 = true := by decide +kernel
private theorem ok_3041340121_6 : scan19 3041340121 6 = true := by decide +kernel
private theorem ok_3041340121_10 : scan19 3041340121 10 = true := by decide +kernel
private theorem ok_3041340121_11 : scan19 3041340121 11 = true := by decide +kernel
private theorem ok_3041340121_12 : scan19 3041340121 12 = true := by decide +kernel
private theorem ok_3041340121_15 : scan19 3041340121 15 = true := by decide +kernel
private theorem ok_3041340121 : scan restMasks prefixMod 3041340121 = true := by
  apply scan_of_t19 3041340121
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3041340121_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3041340121_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3041340121_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3041340121_10
  · exact ok_3041340121_11
  · exact ok_3041340121_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3041340121_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3047187781_2 : scan19 3047187781 2 = true := by decide +kernel
private theorem ok_3047187781_6 : scan19 3047187781 6 = true := by decide +kernel
private theorem ok_3047187781_7 : scan19 3047187781 7 = true := by decide +kernel
private theorem ok_3047187781_8 : scan19 3047187781 8 = true := by decide +kernel
private theorem ok_3047187781_11 : scan19 3047187781 11 = true := by decide +kernel
private theorem ok_3047187781_16 : scan19 3047187781 16 = true := by decide +kernel
private theorem ok_3047187781_18 : scan19 3047187781 18 = true := by decide +kernel
private theorem ok_3047187781 : scan restMasks prefixMod 3047187781 = true := by
  apply scan_of_t19 3047187781
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3047187781_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3047187781_6
  · exact ok_3047187781_7
  · exact ok_3047187781_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3047187781_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3047187781_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3047187781_18
private theorem ok_3093412141_2 : scan19 3093412141 2 = true := by decide +kernel
private theorem ok_3093412141_7 : scan19 3093412141 7 = true := by decide +kernel
private theorem ok_3093412141_9 : scan19 3093412141 9 = true := by decide +kernel
private theorem ok_3093412141_12 : scan19 3093412141 12 = true := by decide +kernel
private theorem ok_3093412141_16 : scan19 3093412141 16 = true := by decide +kernel
private theorem ok_3093412141_17 : scan19 3093412141 17 = true := by decide +kernel
private theorem ok_3093412141_18 : scan19 3093412141 18 = true := by decide +kernel
private theorem ok_3093412141 : scan restMasks prefixMod 3093412141 = true := by
  apply scan_of_t19 3093412141
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3093412141_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3093412141_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3093412141_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3093412141_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3093412141_16
  · exact ok_3093412141_17
  · exact ok_3093412141_18
private theorem ok_3115967401_2 : scan19 3115967401 2 = true := by decide +kernel
private theorem ok_3115967401_6 : scan19 3115967401 6 = true := by decide +kernel
private theorem ok_3115967401_7 : scan19 3115967401 7 = true := by decide +kernel
private theorem ok_3115967401_8 : scan19 3115967401 8 = true := by decide +kernel
private theorem ok_3115967401_11 : scan19 3115967401 11 = true := by decide +kernel
private theorem ok_3115967401_16 : scan19 3115967401 16 = true := by decide +kernel
private theorem ok_3115967401_18 : scan19 3115967401 18 = true := by decide +kernel
private theorem ok_3115967401 : scan restMasks prefixMod 3115967401 = true := by
  apply scan_of_t19 3115967401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3115967401_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3115967401_6
  · exact ok_3115967401_7
  · exact ok_3115967401_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3115967401_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3115967401_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3115967401_18
private theorem ok_3117638161_4 : scan19 3117638161 4 = true := by decide +kernel
private theorem ok_3117638161_6 : scan19 3117638161 6 = true := by decide +kernel
private theorem ok_3117638161_9 : scan19 3117638161 9 = true := by decide +kernel
private theorem ok_3117638161_13 : scan19 3117638161 13 = true := by decide +kernel
private theorem ok_3117638161_14 : scan19 3117638161 14 = true := by decide +kernel
private theorem ok_3117638161_15 : scan19 3117638161 15 = true := by decide +kernel
private theorem ok_3117638161_18 : scan19 3117638161 18 = true := by decide +kernel
private theorem ok_3117638161 : scan restMasks prefixMod 3117638161 = true := by
  apply scan_of_t19 3117638161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3117638161_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3117638161_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3117638161_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3117638161_13
  · exact ok_3117638161_14
  · exact ok_3117638161_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3117638161_18
private theorem ok_3119030461_3 : scan19 3119030461 3 = true := by decide +kernel
private theorem ok_3119030461_4 : scan19 3119030461 4 = true := by decide +kernel
private theorem ok_3119030461_5 : scan19 3119030461 5 = true := by decide +kernel
private theorem ok_3119030461_8 : scan19 3119030461 8 = true := by decide +kernel
private theorem ok_3119030461_13 : scan19 3119030461 13 = true := by decide +kernel
private theorem ok_3119030461_15 : scan19 3119030461 15 = true := by decide +kernel
private theorem ok_3119030461_18 : scan19 3119030461 18 = true := by decide +kernel
private theorem ok_3119030461 : scan restMasks prefixMod 3119030461 = true := by
  apply scan_of_t19 3119030461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3119030461_3
  · exact ok_3119030461_4
  · exact ok_3119030461_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3119030461_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3119030461_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3119030461_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3119030461_18
private theorem ok_3162470221_0 : scan19 3162470221 0 = true := by decide +kernel
private theorem ok_3162470221_5 : scan19 3162470221 5 = true := by decide +kernel
private theorem ok_3162470221_7 : scan19 3162470221 7 = true := by decide +kernel
private theorem ok_3162470221_10 : scan19 3162470221 10 = true := by decide +kernel
private theorem ok_3162470221_14 : scan19 3162470221 14 = true := by decide +kernel
private theorem ok_3162470221_15 : scan19 3162470221 15 = true := by decide +kernel
private theorem ok_3162470221_16 : scan19 3162470221 16 = true := by decide +kernel
private theorem ok_3162470221 : scan restMasks prefixMod 3162470221 = true := by
  apply scan_of_t19 3162470221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3162470221_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3162470221_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3162470221_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3162470221_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3162470221_14
  · exact ok_3162470221_15
  · exact ok_3162470221_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]

def shardList07 : List ℕ := [2766778561,2771790841,2811610621,2816622901,2853379621,2855607301,2887073281,2900439361,2914083901,2926057681,2930234581,2957523661,2978129701,2994280381,3021569461,3022961761,3039112441,3041340121,3047187781,3093412141,3115967401,3117638161,3119030461,3162470221]
theorem shard07_ok : shardList07.all (scan restMasks prefixMod) = true := by
  simp only [shardList07, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_2766778561, ok_2771790841, ok_2811610621, ok_2816622901, ok_2853379621, ok_2855607301, ok_2887073281, ok_2900439361, ok_2914083901, ok_2926057681, ok_2930234581, ok_2957523661, ok_2978129701, ok_2994280381, ok_3021569461, ok_3022961761, ok_3039112441, ok_3041340121, ok_3047187781, ok_3093412141, ok_3115967401, ok_3117638161, ok_3119030461, ok_3162470221⟩

end SierpinskiBitmapRange19
