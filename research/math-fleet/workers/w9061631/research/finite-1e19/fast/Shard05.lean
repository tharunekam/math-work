import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard05 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_2039997961_1 : scan19 2039997961 1 = true := by decide +kernel
private theorem ok_2039997961_2 : scan19 2039997961 2 = true := by decide +kernel
private theorem ok_2039997961_3 : scan19 2039997961 3 = true := by decide +kernel
private theorem ok_2039997961_6 : scan19 2039997961 6 = true := by decide +kernel
private theorem ok_2039997961_11 : scan19 2039997961 11 = true := by decide +kernel
private theorem ok_2039997961_13 : scan19 2039997961 13 = true := by decide +kernel
private theorem ok_2039997961_16 : scan19 2039997961 16 = true := by decide +kernel
private theorem ok_2039997961 : scan restMasks prefixMod 2039997961 = true := by
  apply scan_of_t19 2039997961
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2039997961_1
  · exact ok_2039997961_2
  · exact ok_2039997961_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2039997961_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2039997961_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2039997961_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2039997961_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2048073301_0 : scan19 2048073301 0 = true := by decide +kernel
private theorem ok_2048073301_1 : scan19 2048073301 1 = true := by decide +kernel
private theorem ok_2048073301_2 : scan19 2048073301 2 = true := by decide +kernel
private theorem ok_2048073301_5 : scan19 2048073301 5 = true := by decide +kernel
private theorem ok_2048073301_10 : scan19 2048073301 10 = true := by decide +kernel
private theorem ok_2048073301_12 : scan19 2048073301 12 = true := by decide +kernel
private theorem ok_2048073301_15 : scan19 2048073301 15 = true := by decide +kernel
private theorem ok_2048073301 : scan restMasks prefixMod 2048073301 = true := by
  apply scan_of_t19 2048073301
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2048073301_0
  · exact ok_2048073301_1
  · exact ok_2048073301_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2048073301_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2048073301_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2048073301_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2048073301_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2072020861_0 : scan19 2072020861 0 = true := by decide +kernel
private theorem ok_2072020861_1 : scan19 2072020861 1 = true := by decide +kernel
private theorem ok_2072020861_4 : scan19 2072020861 4 = true := by decide +kernel
private theorem ok_2072020861_9 : scan19 2072020861 9 = true := by decide +kernel
private theorem ok_2072020861_11 : scan19 2072020861 11 = true := by decide +kernel
private theorem ok_2072020861_14 : scan19 2072020861 14 = true := by decide +kernel
private theorem ok_2072020861_18 : scan19 2072020861 18 = true := by decide +kernel
private theorem ok_2072020861 : scan restMasks prefixMod 2072020861 = true := by
  apply scan_of_t19 2072020861
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2072020861_0
  · exact ok_2072020861_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2072020861_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2072020861_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2072020861_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2072020861_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2072020861_18
private theorem ok_2074248541_2 : scan19 2074248541 2 = true := by decide +kernel
private theorem ok_2074248541_3 : scan19 2074248541 3 = true := by decide +kernel
private theorem ok_2074248541_4 : scan19 2074248541 4 = true := by decide +kernel
private theorem ok_2074248541_7 : scan19 2074248541 7 = true := by decide +kernel
private theorem ok_2074248541_12 : scan19 2074248541 12 = true := by decide +kernel
private theorem ok_2074248541_14 : scan19 2074248541 14 = true := by decide +kernel
private theorem ok_2074248541_17 : scan19 2074248541 17 = true := by decide +kernel
private theorem ok_2074248541 : scan restMasks prefixMod 2074248541 = true := by
  apply scan_of_t19 2074248541
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2074248541_2
  · exact ok_2074248541_3
  · exact ok_2074248541_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2074248541_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2074248541_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2074248541_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2074248541_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2080096201_0 : scan19 2080096201 0 = true := by decide +kernel
private theorem ok_2080096201_3 : scan19 2080096201 3 = true := by decide +kernel
private theorem ok_2080096201_8 : scan19 2080096201 8 = true := by decide +kernel
private theorem ok_2080096201_10 : scan19 2080096201 10 = true := by decide +kernel
private theorem ok_2080096201_13 : scan19 2080096201 13 = true := by decide +kernel
private theorem ok_2080096201_17 : scan19 2080096201 17 = true := by decide +kernel
private theorem ok_2080096201_18 : scan19 2080096201 18 = true := by decide +kernel
private theorem ok_2080096201 : scan restMasks prefixMod 2080096201 = true := by
  apply scan_of_t19 2080096201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2080096201_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2080096201_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2080096201_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2080096201_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2080096201_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2080096201_17
  · exact ok_2080096201_18
private theorem ok_2084830021_2 : scan19 2084830021 2 = true := by decide +kernel
private theorem ok_2084830021_3 : scan19 2084830021 3 = true := by decide +kernel
private theorem ok_2084830021_4 : scan19 2084830021 4 = true := by decide +kernel
private theorem ok_2084830021_7 : scan19 2084830021 7 = true := by decide +kernel
private theorem ok_2084830021_12 : scan19 2084830021 12 = true := by decide +kernel
private theorem ok_2084830021_14 : scan19 2084830021 14 = true := by decide +kernel
private theorem ok_2084830021_17 : scan19 2084830021 17 = true := by decide +kernel
private theorem ok_2084830021 : scan restMasks prefixMod 2084830021 = true := by
  apply scan_of_t19 2084830021
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2084830021_2
  · exact ok_2084830021_3
  · exact ok_2084830021_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2084830021_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2084830021_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2084830021_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2084830021_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2119915981_2 : scan19 2119915981 2 = true := by decide +kernel
private theorem ok_2119915981_7 : scan19 2119915981 7 = true := by decide +kernel
private theorem ok_2119915981_9 : scan19 2119915981 9 = true := by decide +kernel
private theorem ok_2119915981_12 : scan19 2119915981 12 = true := by decide +kernel
private theorem ok_2119915981_16 : scan19 2119915981 16 = true := by decide +kernel
private theorem ok_2119915981_17 : scan19 2119915981 17 = true := by decide +kernel
private theorem ok_2119915981_18 : scan19 2119915981 18 = true := by decide +kernel
private theorem ok_2119915981 : scan restMasks prefixMod 2119915981 = true := by
  apply scan_of_t19 2119915981
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2119915981_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2119915981_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2119915981_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2119915981_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2119915981_16
  · exact ok_2119915981_17
  · exact ok_2119915981_18
private theorem ok_2131889761_2 : scan19 2131889761 2 = true := by decide +kernel
private theorem ok_2131889761_6 : scan19 2131889761 6 = true := by decide +kernel
private theorem ok_2131889761_7 : scan19 2131889761 7 = true := by decide +kernel
private theorem ok_2131889761_8 : scan19 2131889761 8 = true := by decide +kernel
private theorem ok_2131889761_11 : scan19 2131889761 11 = true := by decide +kernel
private theorem ok_2131889761_16 : scan19 2131889761 16 = true := by decide +kernel
private theorem ok_2131889761_18 : scan19 2131889761 18 = true := by decide +kernel
private theorem ok_2131889761 : scan restMasks prefixMod 2131889761 = true := by
  apply scan_of_t19 2131889761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2131889761_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2131889761_6
  · exact ok_2131889761_7
  · exact ok_2131889761_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2131889761_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2131889761_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2131889761_18
private theorem ok_2144142001_4 : scan19 2144142001 4 = true := by decide +kernel
private theorem ok_2144142001_6 : scan19 2144142001 6 = true := by decide +kernel
private theorem ok_2144142001_9 : scan19 2144142001 9 = true := by decide +kernel
private theorem ok_2144142001_13 : scan19 2144142001 13 = true := by decide +kernel
private theorem ok_2144142001_14 : scan19 2144142001 14 = true := by decide +kernel
private theorem ok_2144142001_15 : scan19 2144142001 15 = true := by decide +kernel
private theorem ok_2144142001_18 : scan19 2144142001 18 = true := by decide +kernel
private theorem ok_2144142001 : scan restMasks prefixMod 2144142001 = true := by
  apply scan_of_t19 2144142001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2144142001_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2144142001_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2144142001_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2144142001_13
  · exact ok_2144142001_14
  · exact ok_2144142001_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2144142001_18
private theorem ok_2144698921_0 : scan19 2144698921 0 = true := by decide +kernel
private theorem ok_2144698921_2 : scan19 2144698921 2 = true := by decide +kernel
private theorem ok_2144698921_5 : scan19 2144698921 5 = true := by decide +kernel
private theorem ok_2144698921_9 : scan19 2144698921 9 = true := by decide +kernel
private theorem ok_2144698921_10 : scan19 2144698921 10 = true := by decide +kernel
private theorem ok_2144698921_11 : scan19 2144698921 11 = true := by decide +kernel
private theorem ok_2144698921_14 : scan19 2144698921 14 = true := by decide +kernel
private theorem ok_2144698921 : scan restMasks prefixMod 2144698921 = true := by
  apply scan_of_t19 2144698921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2144698921_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2144698921_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2144698921_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2144698921_9
  · exact ok_2144698921_10
  · exact ok_2144698921_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2144698921_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2188974061_0 : scan19 2188974061 0 = true := by decide +kernel
private theorem ok_2188974061_5 : scan19 2188974061 5 = true := by decide +kernel
private theorem ok_2188974061_7 : scan19 2188974061 7 = true := by decide +kernel
private theorem ok_2188974061_10 : scan19 2188974061 10 = true := by decide +kernel
private theorem ok_2188974061_14 : scan19 2188974061 14 = true := by decide +kernel
private theorem ok_2188974061_15 : scan19 2188974061 15 = true := by decide +kernel
private theorem ok_2188974061_16 : scan19 2188974061 16 = true := by decide +kernel
private theorem ok_2188974061 : scan restMasks prefixMod 2188974061 = true := by
  apply scan_of_t19 2188974061
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2188974061_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2188974061_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2188974061_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2188974061_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2188974061_14
  · exact ok_2188974061_15
  · exact ok_2188974061_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2195378641_2 : scan19 2195378641 2 = true := by decide +kernel
private theorem ok_2195378641_6 : scan19 2195378641 6 = true := by decide +kernel
private theorem ok_2195378641_7 : scan19 2195378641 7 = true := by decide +kernel
private theorem ok_2195378641_8 : scan19 2195378641 8 = true := by decide +kernel
private theorem ok_2195378641_11 : scan19 2195378641 11 = true := by decide +kernel
private theorem ok_2195378641_16 : scan19 2195378641 16 = true := by decide +kernel
private theorem ok_2195378641_18 : scan19 2195378641 18 = true := by decide +kernel
private theorem ok_2195378641 : scan restMasks prefixMod 2195378641 = true := by
  apply scan_of_t19 2195378641
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2195378641_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2195378641_6
  · exact ok_2195378641_7
  · exact ok_2195378641_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2195378641_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2195378641_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2195378641_18
private theorem ok_2208744721_1 : scan19 2208744721 1 = true := by decide +kernel
private theorem ok_2208744721_5 : scan19 2208744721 5 = true := by decide +kernel
private theorem ok_2208744721_6 : scan19 2208744721 6 = true := by decide +kernel
private theorem ok_2208744721_7 : scan19 2208744721 7 = true := by decide +kernel
private theorem ok_2208744721_10 : scan19 2208744721 10 = true := by decide +kernel
private theorem ok_2208744721_15 : scan19 2208744721 15 = true := by decide +kernel
private theorem ok_2208744721_17 : scan19 2208744721 17 = true := by decide +kernel
private theorem ok_2208744721 : scan restMasks prefixMod 2208744721 = true := by
  apply scan_of_t19 2208744721
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2208744721_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2208744721_5
  · exact ok_2208744721_6
  · exact ok_2208744721_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2208744721_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2208744721_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2208744721_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2244944521_2 : scan19 2244944521 2 = true := by decide +kernel
private theorem ok_2244944521_4 : scan19 2244944521 4 = true := by decide +kernel
private theorem ok_2244944521_7 : scan19 2244944521 7 = true := by decide +kernel
private theorem ok_2244944521_11 : scan19 2244944521 11 = true := by decide +kernel
private theorem ok_2244944521_12 : scan19 2244944521 12 = true := by decide +kernel
private theorem ok_2244944521_13 : scan19 2244944521 13 = true := by decide +kernel
private theorem ok_2244944521_16 : scan19 2244944521 16 = true := by decide +kernel
private theorem ok_2244944521 : scan restMasks prefixMod 2244944521 = true := by
  apply scan_of_t19 2244944521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2244944521_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2244944521_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2244944521_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2244944521_11
  · exact ok_2244944521_12
  · exact ok_2244944521_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2244944521_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2265829021_4 : scan19 2265829021 4 = true := by decide +kernel
private theorem ok_2265829021_6 : scan19 2265829021 6 = true := by decide +kernel
private theorem ok_2265829021_9 : scan19 2265829021 9 = true := by decide +kernel
private theorem ok_2265829021_13 : scan19 2265829021 13 = true := by decide +kernel
private theorem ok_2265829021_14 : scan19 2265829021 14 = true := by decide +kernel
private theorem ok_2265829021_15 : scan19 2265829021 15 = true := by decide +kernel
private theorem ok_2265829021_18 : scan19 2265829021 18 = true := by decide +kernel
private theorem ok_2265829021 : scan restMasks prefixMod 2265829021 = true := by
  apply scan_of_t19 2265829021
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2265829021_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2265829021_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2265829021_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2265829021_13
  · exact ok_2265829021_14
  · exact ok_2265829021_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2265829021_18
private theorem ok_2278638181_2 : scan19 2278638181 2 = true := by decide +kernel
private theorem ok_2278638181_7 : scan19 2278638181 7 = true := by decide +kernel
private theorem ok_2278638181_9 : scan19 2278638181 9 = true := by decide +kernel
private theorem ok_2278638181_12 : scan19 2278638181 12 = true := by decide +kernel
private theorem ok_2278638181_16 : scan19 2278638181 16 = true := by decide +kernel
private theorem ok_2278638181_17 : scan19 2278638181 17 = true := by decide +kernel
private theorem ok_2278638181_18 : scan19 2278638181 18 = true := by decide +kernel
private theorem ok_2278638181 : scan restMasks prefixMod 2278638181 = true := by
  apply scan_of_t19 2278638181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2278638181_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2278638181_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2278638181_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2278638181_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2278638181_16
  · exact ok_2278638181_17
  · exact ok_2278638181_18
private theorem ok_2279195101_3 : scan19 2279195101 3 = true := by decide +kernel
private theorem ok_2279195101_5 : scan19 2279195101 5 = true := by decide +kernel
private theorem ok_2279195101_8 : scan19 2279195101 8 = true := by decide +kernel
private theorem ok_2279195101_12 : scan19 2279195101 12 = true := by decide +kernel
private theorem ok_2279195101_13 : scan19 2279195101 13 = true := by decide +kernel
private theorem ok_2279195101_14 : scan19 2279195101 14 = true := by decide +kernel
private theorem ok_2279195101_17 : scan19 2279195101 17 = true := by decide +kernel
private theorem ok_2279195101 : scan restMasks prefixMod 2279195101 = true := by
  apply scan_of_t19 2279195101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2279195101_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2279195101_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2279195101_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2279195101_12
  · exact ok_2279195101_13
  · exact ok_2279195101_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2279195101_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2350480861_4 : scan19 2350480861 4 = true := by decide +kernel
private theorem ok_2350480861_6 : scan19 2350480861 6 = true := by decide +kernel
private theorem ok_2350480861_9 : scan19 2350480861 9 = true := by decide +kernel
private theorem ok_2350480861_13 : scan19 2350480861 13 = true := by decide +kernel
private theorem ok_2350480861_14 : scan19 2350480861 14 = true := by decide +kernel
private theorem ok_2350480861_15 : scan19 2350480861 15 = true := by decide +kernel
private theorem ok_2350480861_18 : scan19 2350480861 18 = true := by decide +kernel
private theorem ok_2350480861 : scan restMasks prefixMod 2350480861 = true := by
  apply scan_of_t19 2350480861
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2350480861_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2350480861_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2350480861_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2350480861_13
  · exact ok_2350480861_14
  · exact ok_2350480861_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2350480861_18
private theorem ok_2395312921_0 : scan19 2395312921 0 = true := by decide +kernel
private theorem ok_2395312921_5 : scan19 2395312921 5 = true := by decide +kernel
private theorem ok_2395312921_7 : scan19 2395312921 7 = true := by decide +kernel
private theorem ok_2395312921_10 : scan19 2395312921 10 = true := by decide +kernel
private theorem ok_2395312921_14 : scan19 2395312921 14 = true := by decide +kernel
private theorem ok_2395312921_15 : scan19 2395312921 15 = true := by decide +kernel
private theorem ok_2395312921_16 : scan19 2395312921 16 = true := by decide +kernel
private theorem ok_2395312921 : scan restMasks prefixMod 2395312921 = true := by
  apply scan_of_t19 2395312921
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2395312921_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2395312921_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2395312921_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2395312921_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2395312921_14
  · exact ok_2395312921_15
  · exact ok_2395312921_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2400325201_2 : scan19 2400325201 2 = true := by decide +kernel
private theorem ok_2400325201_7 : scan19 2400325201 7 = true := by decide +kernel
private theorem ok_2400325201_9 : scan19 2400325201 9 = true := by decide +kernel
private theorem ok_2400325201_12 : scan19 2400325201 12 = true := by decide +kernel
private theorem ok_2400325201_16 : scan19 2400325201 16 = true := by decide +kernel
private theorem ok_2400325201_17 : scan19 2400325201 17 = true := by decide +kernel
private theorem ok_2400325201_18 : scan19 2400325201 18 = true := by decide +kernel
private theorem ok_2400325201 : scan restMasks prefixMod 2400325201 = true := by
  apply scan_of_t19 2400325201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2400325201_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2400325201_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2400325201_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2400325201_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2400325201_16
  · exact ok_2400325201_17
  · exact ok_2400325201_18
private theorem ok_2419538941_2 : scan19 2419538941 2 = true := by decide +kernel
private theorem ok_2419538941_4 : scan19 2419538941 4 = true := by decide +kernel
private theorem ok_2419538941_7 : scan19 2419538941 7 = true := by decide +kernel
private theorem ok_2419538941_11 : scan19 2419538941 11 = true := by decide +kernel
private theorem ok_2419538941_12 : scan19 2419538941 12 = true := by decide +kernel
private theorem ok_2419538941_13 : scan19 2419538941 13 = true := by decide +kernel
private theorem ok_2419538941_16 : scan19 2419538941 16 = true := by decide +kernel
private theorem ok_2419538941 : scan restMasks prefixMod 2419538941 = true := by
  apply scan_of_t19 2419538941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2419538941_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2419538941_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2419538941_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2419538941_11
  · exact ok_2419538941_12
  · exact ok_2419538941_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2419538941_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2427335821_3 : scan19 2427335821 3 = true := by decide +kernel
private theorem ok_2427335821_5 : scan19 2427335821 5 = true := by decide +kernel
private theorem ok_2427335821_8 : scan19 2427335821 8 = true := by decide +kernel
private theorem ok_2427335821_12 : scan19 2427335821 12 = true := by decide +kernel
private theorem ok_2427335821_13 : scan19 2427335821 13 = true := by decide +kernel
private theorem ok_2427335821_14 : scan19 2427335821 14 = true := by decide +kernel
private theorem ok_2427335821_17 : scan19 2427335821 17 = true := by decide +kernel
private theorem ok_2427335821 : scan restMasks prefixMod 2427335821 = true := by
  apply scan_of_t19 2427335821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2427335821_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2427335821_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2427335821_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2427335821_12
  · exact ok_2427335821_13
  · exact ok_2427335821_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2427335821_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2430677341_0 : scan19 2430677341 0 = true := by decide +kernel
private theorem ok_2430677341_3 : scan19 2430677341 3 = true := by decide +kernel
private theorem ok_2430677341_7 : scan19 2430677341 7 = true := by decide +kernel
private theorem ok_2430677341_8 : scan19 2430677341 8 = true := by decide +kernel
private theorem ok_2430677341_9 : scan19 2430677341 9 = true := by decide +kernel
private theorem ok_2430677341_12 : scan19 2430677341 12 = true := by decide +kernel
private theorem ok_2430677341_17 : scan19 2430677341 17 = true := by decide +kernel
private theorem ok_2430677341 : scan restMasks prefixMod 2430677341 = true := by
  apply scan_of_t19 2430677341
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2430677341_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2430677341_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2430677341_7
  · exact ok_2430677341_8
  · exact ok_2430677341_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2430677341_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2430677341_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_2439309601_2 : scan19 2439309601 2 = true := by decide +kernel
private theorem ok_2439309601_3 : scan19 2439309601 3 = true := by decide +kernel
private theorem ok_2439309601_4 : scan19 2439309601 4 = true := by decide +kernel
private theorem ok_2439309601_7 : scan19 2439309601 7 = true := by decide +kernel
private theorem ok_2439309601_12 : scan19 2439309601 12 = true := by decide +kernel
private theorem ok_2439309601_14 : scan19 2439309601 14 = true := by decide +kernel
private theorem ok_2439309601_17 : scan19 2439309601 17 = true := by decide +kernel
private theorem ok_2439309601 : scan restMasks prefixMod 2439309601 = true := by
  apply scan_of_t19 2439309601
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2439309601_2
  · exact ok_2439309601_3
  · exact ok_2439309601_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2439309601_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2439309601_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2439309601_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2439309601_17
  · simp [scan19, fastBit, prefixMod]

def shardList05 : List ℕ := [2039997961,2048073301,2072020861,2074248541,2080096201,2084830021,2119915981,2131889761,2144142001,2144698921,2188974061,2195378641,2208744721,2244944521,2265829021,2278638181,2279195101,2350480861,2395312921,2400325201,2419538941,2427335821,2430677341,2439309601]
theorem shard05_ok : shardList05.all (scan restMasks prefixMod) = true := by
  simp only [shardList05, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_2039997961, ok_2048073301, ok_2072020861, ok_2074248541, ok_2080096201, ok_2084830021, ok_2119915981, ok_2131889761, ok_2144142001, ok_2144698921, ok_2188974061, ok_2195378641, ok_2208744721, ok_2244944521, ok_2265829021, ok_2278638181, ok_2279195101, ok_2350480861, ok_2395312921, ok_2400325201, ok_2419538941, ok_2427335821, ok_2430677341, ok_2439309601⟩

end SierpinskiBitmapRange19
