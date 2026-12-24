import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard14 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_5549707801_2 : scan19 5549707801 2 = true := by decide +kernel
private theorem ok_5549707801_6 : scan19 5549707801 6 = true := by decide +kernel
private theorem ok_5549707801_7 : scan19 5549707801 7 = true := by decide +kernel
private theorem ok_5549707801_8 : scan19 5549707801 8 = true := by decide +kernel
private theorem ok_5549707801_11 : scan19 5549707801 11 = true := by decide +kernel
private theorem ok_5549707801_16 : scan19 5549707801 16 = true := by decide +kernel
private theorem ok_5549707801_18 : scan19 5549707801 18 = true := by decide +kernel
private theorem ok_5549707801 : scan restMasks prefixMod 5549707801 = true := by
  apply scan_of_t19 5549707801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5549707801_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5549707801_6
  · exact ok_5549707801_7
  · exact ok_5549707801_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5549707801_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5549707801_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5549707801_18
private theorem ok_5571984601_0 : scan19 5571984601 0 = true := by decide +kernel
private theorem ok_5571984601_3 : scan19 5571984601 3 = true := by decide +kernel
private theorem ok_5571984601_8 : scan19 5571984601 8 = true := by decide +kernel
private theorem ok_5571984601_10 : scan19 5571984601 10 = true := by decide +kernel
private theorem ok_5571984601_13 : scan19 5571984601 13 = true := by decide +kernel
private theorem ok_5571984601_17 : scan19 5571984601 17 = true := by decide +kernel
private theorem ok_5571984601_18 : scan19 5571984601 18 = true := by decide +kernel
private theorem ok_5571984601 : scan restMasks prefixMod 5571984601 = true := by
  apply scan_of_t19 5571984601
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5571984601_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5571984601_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5571984601_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5571984601_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5571984601_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5571984601_17
  · exact ok_5571984601_18
private theorem ok_5594539861_0 : scan19 5594539861 0 = true := by decide +kernel
private theorem ok_5594539861_3 : scan19 5594539861 3 = true := by decide +kernel
private theorem ok_5594539861_7 : scan19 5594539861 7 = true := by decide +kernel
private theorem ok_5594539861_8 : scan19 5594539861 8 = true := by decide +kernel
private theorem ok_5594539861_9 : scan19 5594539861 9 = true := by decide +kernel
private theorem ok_5594539861_12 : scan19 5594539861 12 = true := by decide +kernel
private theorem ok_5594539861_17 : scan19 5594539861 17 = true := by decide +kernel
private theorem ok_5594539861 : scan restMasks prefixMod 5594539861 = true := by
  apply scan_of_t19 5594539861
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5594539861_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5594539861_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5594539861_7
  · exact ok_5594539861_8
  · exact ok_5594539861_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5594539861_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5594539861_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5596210621_0 : scan19 5596210621 0 = true := by decide +kernel
private theorem ok_5596210621_5 : scan19 5596210621 5 = true := by decide +kernel
private theorem ok_5596210621_7 : scan19 5596210621 7 = true := by decide +kernel
private theorem ok_5596210621_10 : scan19 5596210621 10 = true := by decide +kernel
private theorem ok_5596210621_14 : scan19 5596210621 14 = true := by decide +kernel
private theorem ok_5596210621_15 : scan19 5596210621 15 = true := by decide +kernel
private theorem ok_5596210621_16 : scan19 5596210621 16 = true := by decide +kernel
private theorem ok_5596210621 : scan restMasks prefixMod 5596210621 = true := by
  apply scan_of_t19 5596210621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5596210621_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5596210621_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5596210621_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5596210621_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5596210621_14
  · exact ok_5596210621_15
  · exact ok_5596210621_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5597602921_0 : scan19 5597602921 0 = true := by decide +kernel
private theorem ok_5597602921_4 : scan19 5597602921 4 = true := by decide +kernel
private theorem ok_5597602921_5 : scan19 5597602921 5 = true := by decide +kernel
private theorem ok_5597602921_6 : scan19 5597602921 6 = true := by decide +kernel
private theorem ok_5597602921_9 : scan19 5597602921 9 = true := by decide +kernel
private theorem ok_5597602921_14 : scan19 5597602921 14 = true := by decide +kernel
private theorem ok_5597602921_16 : scan19 5597602921 16 = true := by decide +kernel
private theorem ok_5597602921 : scan restMasks prefixMod 5597602921 = true := by
  apply scan_of_t19 5597602921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5597602921_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5597602921_4
  · exact ok_5597602921_5
  · exact ok_5597602921_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5597602921_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5597602921_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5597602921_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5664990241_0 : scan19 5664990241 0 = true := by decide +kernel
private theorem ok_5664990241_5 : scan19 5664990241 5 = true := by decide +kernel
private theorem ok_5664990241_7 : scan19 5664990241 7 = true := by decide +kernel
private theorem ok_5664990241_10 : scan19 5664990241 10 = true := by decide +kernel
private theorem ok_5664990241_14 : scan19 5664990241 14 = true := by decide +kernel
private theorem ok_5664990241_15 : scan19 5664990241 15 = true := by decide +kernel
private theorem ok_5664990241_16 : scan19 5664990241 16 = true := by decide +kernel
private theorem ok_5664990241 : scan restMasks prefixMod 5664990241 = true := by
  apply scan_of_t19 5664990241
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5664990241_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5664990241_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5664990241_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5664990241_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5664990241_14
  · exact ok_5664990241_15
  · exact ok_5664990241_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5667217921_0 : scan19 5667217921 0 = true := by decide +kernel
private theorem ok_5667217921_3 : scan19 5667217921 3 = true := by decide +kernel
private theorem ok_5667217921_8 : scan19 5667217921 8 = true := by decide +kernel
private theorem ok_5667217921_10 : scan19 5667217921 10 = true := by decide +kernel
private theorem ok_5667217921_13 : scan19 5667217921 13 = true := by decide +kernel
private theorem ok_5667217921_17 : scan19 5667217921 17 = true := by decide +kernel
private theorem ok_5667217921_18 : scan19 5667217921 18 = true := by decide +kernel
private theorem ok_5667217921 : scan restMasks prefixMod 5667217921 = true := by
  apply scan_of_t19 5667217921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5667217921_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5667217921_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5667217921_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5667217921_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5667217921_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5667217921_17
  · exact ok_5667217921_18
private theorem ok_5700076201_0 : scan19 5700076201 0 = true := by decide +kernel
private theorem ok_5700076201_2 : scan19 5700076201 2 = true := by decide +kernel
private theorem ok_5700076201_5 : scan19 5700076201 5 = true := by decide +kernel
private theorem ok_5700076201_9 : scan19 5700076201 9 = true := by decide +kernel
private theorem ok_5700076201_10 : scan19 5700076201 10 = true := by decide +kernel
private theorem ok_5700076201_11 : scan19 5700076201 11 = true := by decide +kernel
private theorem ok_5700076201_14 : scan19 5700076201 14 = true := by decide +kernel
private theorem ok_5700076201 : scan restMasks prefixMod 5700076201 = true := by
  apply scan_of_t19 5700076201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5700076201_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5700076201_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5700076201_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5700076201_9
  · exact ok_5700076201_10
  · exact ok_5700076201_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5700076201_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5712049981_0 : scan19 5712049981 0 = true := by decide +kernel
private theorem ok_5712049981_1 : scan19 5712049981 1 = true := by decide +kernel
private theorem ok_5712049981_4 : scan19 5712049981 4 = true := by decide +kernel
private theorem ok_5712049981_9 : scan19 5712049981 9 = true := by decide +kernel
private theorem ok_5712049981_11 : scan19 5712049981 11 = true := by decide +kernel
private theorem ok_5712049981_14 : scan19 5712049981 14 = true := by decide +kernel
private theorem ok_5712049981_18 : scan19 5712049981 18 = true := by decide +kernel
private theorem ok_5712049981 : scan restMasks prefixMod 5712049981 = true := by
  apply scan_of_t19 5712049981
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5712049981_0
  · exact ok_5712049981_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5712049981_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5712049981_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5712049981_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5712049981_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5712049981_18
private theorem ok_5724302221_2 : scan19 5724302221 2 = true := by decide +kernel
private theorem ok_5724302221_6 : scan19 5724302221 6 = true := by decide +kernel
private theorem ok_5724302221_7 : scan19 5724302221 7 = true := by decide +kernel
private theorem ok_5724302221_8 : scan19 5724302221 8 = true := by decide +kernel
private theorem ok_5724302221_11 : scan19 5724302221 11 = true := by decide +kernel
private theorem ok_5724302221_16 : scan19 5724302221 16 = true := by decide +kernel
private theorem ok_5724302221_18 : scan19 5724302221 18 = true := by decide +kernel
private theorem ok_5724302221 : scan restMasks prefixMod 5724302221 = true := by
  apply scan_of_t19 5724302221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5724302221_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5724302221_6
  · exact ok_5724302221_7
  · exact ok_5724302221_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5724302221_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5724302221_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5724302221_18
private theorem ok_5735440621_2 : scan19 5735440621 2 = true := by decide +kernel
private theorem ok_5735440621_3 : scan19 5735440621 3 = true := by decide +kernel
private theorem ok_5735440621_4 : scan19 5735440621 4 = true := by decide +kernel
private theorem ok_5735440621_7 : scan19 5735440621 7 = true := by decide +kernel
private theorem ok_5735440621_12 : scan19 5735440621 12 = true := by decide +kernel
private theorem ok_5735440621_14 : scan19 5735440621 14 = true := by decide +kernel
private theorem ok_5735440621_17 : scan19 5735440621 17 = true := by decide +kernel
private theorem ok_5735440621 : scan restMasks prefixMod 5735440621 = true := by
  apply scan_of_t19 5735440621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5735440621_2
  · exact ok_5735440621_3
  · exact ok_5735440621_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5735440621_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5735440621_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5735440621_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5735440621_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5783335741_0 : scan19 5783335741 0 = true := by decide +kernel
private theorem ok_5783335741_1 : scan19 5783335741 1 = true := by decide +kernel
private theorem ok_5783335741_2 : scan19 5783335741 2 = true := by decide +kernel
private theorem ok_5783335741_5 : scan19 5783335741 5 = true := by decide +kernel
private theorem ok_5783335741_10 : scan19 5783335741 10 = true := by decide +kernel
private theorem ok_5783335741_12 : scan19 5783335741 12 = true := by decide +kernel
private theorem ok_5783335741_15 : scan19 5783335741 15 = true := by decide +kernel
private theorem ok_5783335741 : scan restMasks prefixMod 5783335741 = true := by
  apply scan_of_t19 5783335741
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5783335741_0
  · exact ok_5783335741_1
  · exact ok_5783335741_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5783335741_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5783335741_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5783335741_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5783335741_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5788904941_0 : scan19 5788904941 0 = true := by decide +kernel
private theorem ok_5788904941_3 : scan19 5788904941 3 = true := by decide +kernel
private theorem ok_5788904941_8 : scan19 5788904941 8 = true := by decide +kernel
private theorem ok_5788904941_10 : scan19 5788904941 10 = true := by decide +kernel
private theorem ok_5788904941_13 : scan19 5788904941 13 = true := by decide +kernel
private theorem ok_5788904941_17 : scan19 5788904941 17 = true := by decide +kernel
private theorem ok_5788904941_18 : scan19 5788904941 18 = true := by decide +kernel
private theorem ok_5788904941 : scan restMasks prefixMod 5788904941 = true := by
  apply scan_of_t19 5788904941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5788904941_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5788904941_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5788904941_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5788904941_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5788904941_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5788904941_17
  · exact ok_5788904941_18
private theorem ok_5799486421_0 : scan19 5799486421 0 = true := by decide +kernel
private theorem ok_5799486421_3 : scan19 5799486421 3 = true := by decide +kernel
private theorem ok_5799486421_8 : scan19 5799486421 8 = true := by decide +kernel
private theorem ok_5799486421_10 : scan19 5799486421 10 = true := by decide +kernel
private theorem ok_5799486421_13 : scan19 5799486421 13 = true := by decide +kernel
private theorem ok_5799486421_17 : scan19 5799486421 17 = true := by decide +kernel
private theorem ok_5799486421_18 : scan19 5799486421 18 = true := by decide +kernel
private theorem ok_5799486421 : scan restMasks prefixMod 5799486421 = true := by
  apply scan_of_t19 5799486421
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5799486421_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5799486421_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5799486421_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5799486421_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5799486421_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5799486421_17
  · exact ok_5799486421_18
private theorem ok_5808118681_3 : scan19 5808118681 3 = true := by decide +kernel
private theorem ok_5808118681_5 : scan19 5808118681 5 = true := by decide +kernel
private theorem ok_5808118681_8 : scan19 5808118681 8 = true := by decide +kernel
private theorem ok_5808118681_12 : scan19 5808118681 12 = true := by decide +kernel
private theorem ok_5808118681_13 : scan19 5808118681 13 = true := by decide +kernel
private theorem ok_5808118681_14 : scan19 5808118681 14 = true := by decide +kernel
private theorem ok_5808118681_17 : scan19 5808118681 17 = true := by decide +kernel
private theorem ok_5808118681 : scan restMasks prefixMod 5808118681 = true := by
  apply scan_of_t19 5808118681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5808118681_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5808118681_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5808118681_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5808118681_12
  · exact ok_5808118681_13
  · exact ok_5808118681_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5808118681_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5825104741_0 : scan19 5825104741 0 = true := by decide +kernel
private theorem ok_5825104741_4 : scan19 5825104741 4 = true := by decide +kernel
private theorem ok_5825104741_5 : scan19 5825104741 5 = true := by decide +kernel
private theorem ok_5825104741_6 : scan19 5825104741 6 = true := by decide +kernel
private theorem ok_5825104741_9 : scan19 5825104741 9 = true := by decide +kernel
private theorem ok_5825104741_14 : scan19 5825104741 14 = true := by decide +kernel
private theorem ok_5825104741_16 : scan19 5825104741 16 = true := by decide +kernel
private theorem ok_5825104741 : scan restMasks prefixMod 5825104741 = true := by
  apply scan_of_t19 5825104741
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5825104741_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5825104741_4
  · exact ok_5825104741_5
  · exact ok_5825104741_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5825104741_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5825104741_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5825104741_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5852950741_4 : scan19 5852950741 4 = true := by decide +kernel
private theorem ok_5852950741_6 : scan19 5852950741 6 = true := by decide +kernel
private theorem ok_5852950741_9 : scan19 5852950741 9 = true := by decide +kernel
private theorem ok_5852950741_13 : scan19 5852950741 13 = true := by decide +kernel
private theorem ok_5852950741_14 : scan19 5852950741 14 = true := by decide +kernel
private theorem ok_5852950741_15 : scan19 5852950741 15 = true := by decide +kernel
private theorem ok_5852950741_18 : scan19 5852950741 18 = true := by decide +kernel
private theorem ok_5852950741 : scan restMasks prefixMod 5852950741 = true := by
  apply scan_of_t19 5852950741
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5852950741_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5852950741_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5852950741_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5852950741_13
  · exact ok_5852950741_14
  · exact ok_5852950741_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5852950741_18
private theorem ok_5858798401_0 : scan19 5858798401 0 = true := by decide +kernel
private theorem ok_5858798401_2 : scan19 5858798401 2 = true := by decide +kernel
private theorem ok_5858798401_5 : scan19 5858798401 5 = true := by decide +kernel
private theorem ok_5858798401_9 : scan19 5858798401 9 = true := by decide +kernel
private theorem ok_5858798401_10 : scan19 5858798401 10 = true := by decide +kernel
private theorem ok_5858798401_11 : scan19 5858798401 11 = true := by decide +kernel
private theorem ok_5858798401_14 : scan19 5858798401 14 = true := by decide +kernel
private theorem ok_5858798401 : scan restMasks prefixMod 5858798401 = true := by
  apply scan_of_t19 5858798401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5858798401_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5858798401_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5858798401_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5858798401_9
  · exact ok_5858798401_10
  · exact ok_5858798401_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5858798401_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5859355321_1 : scan19 5859355321 1 = true := by decide +kernel
private theorem ok_5859355321_5 : scan19 5859355321 5 = true := by decide +kernel
private theorem ok_5859355321_6 : scan19 5859355321 6 = true := by decide +kernel
private theorem ok_5859355321_7 : scan19 5859355321 7 = true := by decide +kernel
private theorem ok_5859355321_10 : scan19 5859355321 10 = true := by decide +kernel
private theorem ok_5859355321_15 : scan19 5859355321 15 = true := by decide +kernel
private theorem ok_5859355321_17 : scan19 5859355321 17 = true := by decide +kernel
private theorem ok_5859355321 : scan restMasks prefixMod 5859355321 = true := by
  apply scan_of_t19 5859355321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5859355321_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5859355321_5
  · exact ok_5859355321_6
  · exact ok_5859355321_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5859355321_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5859355321_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5859355321_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5895555121_2 : scan19 5895555121 2 = true := by decide +kernel
private theorem ok_5895555121_4 : scan19 5895555121 4 = true := by decide +kernel
private theorem ok_5895555121_7 : scan19 5895555121 7 = true := by decide +kernel
private theorem ok_5895555121_11 : scan19 5895555121 11 = true := by decide +kernel
private theorem ok_5895555121_12 : scan19 5895555121 12 = true := by decide +kernel
private theorem ok_5895555121_13 : scan19 5895555121 13 = true := by decide +kernel
private theorem ok_5895555121_16 : scan19 5895555121 16 = true := by decide +kernel
private theorem ok_5895555121 : scan restMasks prefixMod 5895555121 = true := by
  apply scan_of_t19 5895555121
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5895555121_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5895555121_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5895555121_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5895555121_11
  · exact ok_5895555121_12
  · exact ok_5895555121_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5895555121_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5903630461_1 : scan19 5903630461 1 = true := by decide +kernel
private theorem ok_5903630461_3 : scan19 5903630461 3 = true := by decide +kernel
private theorem ok_5903630461_6 : scan19 5903630461 6 = true := by decide +kernel
private theorem ok_5903630461_10 : scan19 5903630461 10 = true := by decide +kernel
private theorem ok_5903630461_11 : scan19 5903630461 11 = true := by decide +kernel
private theorem ok_5903630461_12 : scan19 5903630461 12 = true := by decide +kernel
private theorem ok_5903630461_15 : scan19 5903630461 15 = true := by decide +kernel
private theorem ok_5903630461 : scan restMasks prefixMod 5903630461 = true := by
  apply scan_of_t19 5903630461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5903630461_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5903630461_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5903630461_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5903630461_10
  · exact ok_5903630461_11
  · exact ok_5903630461_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5903630461_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5940387181_3 : scan19 5940387181 3 = true := by decide +kernel
private theorem ok_5940387181_5 : scan19 5940387181 5 = true := by decide +kernel
private theorem ok_5940387181_8 : scan19 5940387181 8 = true := by decide +kernel
private theorem ok_5940387181_12 : scan19 5940387181 12 = true := by decide +kernel
private theorem ok_5940387181_13 : scan19 5940387181 13 = true := by decide +kernel
private theorem ok_5940387181_14 : scan19 5940387181 14 = true := by decide +kernel
private theorem ok_5940387181_17 : scan19 5940387181 17 = true := by decide +kernel
private theorem ok_5940387181 : scan restMasks prefixMod 5940387181 = true := by
  apply scan_of_t19 5940387181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5940387181_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5940387181_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5940387181_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5940387181_12
  · exact ok_5940387181_13
  · exact ok_5940387181_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5940387181_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5943450241_0 : scan19 5943450241 0 = true := by decide +kernel
private theorem ok_5943450241_2 : scan19 5943450241 2 = true := by decide +kernel
private theorem ok_5943450241_5 : scan19 5943450241 5 = true := by decide +kernel
private theorem ok_5943450241_9 : scan19 5943450241 9 = true := by decide +kernel
private theorem ok_5943450241_10 : scan19 5943450241 10 = true := by decide +kernel
private theorem ok_5943450241_11 : scan19 5943450241 11 = true := by decide +kernel
private theorem ok_5943450241_14 : scan19 5943450241 14 = true := by decide +kernel
private theorem ok_5943450241 : scan restMasks prefixMod 5943450241 = true := by
  apply scan_of_t19 5943450241
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5943450241_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5943450241_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5943450241_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5943450241_9
  · exact ok_5943450241_10
  · exact ok_5943450241_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5943450241_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_5959600921_0 : scan19 5959600921 0 = true := by decide +kernel
private theorem ok_5959600921_3 : scan19 5959600921 3 = true := by decide +kernel
private theorem ok_5959600921_7 : scan19 5959600921 7 = true := by decide +kernel
private theorem ok_5959600921_8 : scan19 5959600921 8 = true := by decide +kernel
private theorem ok_5959600921_9 : scan19 5959600921 9 = true := by decide +kernel
private theorem ok_5959600921_12 : scan19 5959600921 12 = true := by decide +kernel
private theorem ok_5959600921_17 : scan19 5959600921 17 = true := by decide +kernel
private theorem ok_5959600921 : scan restMasks prefixMod 5959600921 = true := by
  apply scan_of_t19 5959600921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5959600921_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5959600921_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5959600921_7
  · exact ok_5959600921_8
  · exact ok_5959600921_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5959600921_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5959600921_17
  · simp [scan19, fastBit, prefixMod]

def shardList14 : List ℕ := [5549707801,5571984601,5594539861,5596210621,5597602921,5664990241,5667217921,5700076201,5712049981,5724302221,5735440621,5783335741,5788904941,5799486421,5808118681,5825104741,5852950741,5858798401,5859355321,5895555121,5903630461,5940387181,5943450241,5959600921]
theorem shard14_ok : shardList14.all (scan restMasks prefixMod) = true := by
  simp only [shardList14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_5549707801, ok_5571984601, ok_5594539861, ok_5596210621, ok_5597602921, ok_5664990241, ok_5667217921, ok_5700076201, ok_5712049981, ok_5724302221, ok_5735440621, ok_5783335741, ok_5788904941, ok_5799486421, ok_5808118681, ok_5825104741, ok_5852950741, ok_5858798401, ok_5859355321, ok_5895555121, ok_5903630461, ok_5940387181, ok_5943450241, ok_5959600921⟩

end SierpinskiBitmapRange19
