import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard09 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_3565958761_0 : scan19 3565958761 0 = true := by decide +kernel
private theorem ok_3565958761_4 : scan19 3565958761 4 = true := by decide +kernel
private theorem ok_3565958761_5 : scan19 3565958761 5 = true := by decide +kernel
private theorem ok_3565958761_6 : scan19 3565958761 6 = true := by decide +kernel
private theorem ok_3565958761_9 : scan19 3565958761 9 = true := by decide +kernel
private theorem ok_3565958761_14 : scan19 3565958761 14 = true := by decide +kernel
private theorem ok_3565958761_16 : scan19 3565958761 16 = true := by decide +kernel
private theorem ok_3565958761 : scan restMasks prefixMod 3565958761 = true := by
  apply scan_of_t19 3565958761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3565958761_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3565958761_4
  · exact ok_3565958761_5
  · exact ok_3565958761_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3565958761_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3565958761_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3565958761_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3580160221_2 : scan19 3580160221 2 = true := by decide +kernel
private theorem ok_3580160221_7 : scan19 3580160221 7 = true := by decide +kernel
private theorem ok_3580160221_9 : scan19 3580160221 9 = true := by decide +kernel
private theorem ok_3580160221_12 : scan19 3580160221 12 = true := by decide +kernel
private theorem ok_3580160221_16 : scan19 3580160221 16 = true := by decide +kernel
private theorem ok_3580160221_17 : scan19 3580160221 17 = true := by decide +kernel
private theorem ok_3580160221_18 : scan19 3580160221 18 = true := by decide +kernel
private theorem ok_3580160221 : scan restMasks prefixMod 3580160221 = true := by
  apply scan_of_t19 3580160221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3580160221_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3580160221_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3580160221_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3580160221_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3580160221_16
  · exact ok_3580160221_17
  · exact ok_3580160221_18
private theorem ok_3596310901_0 : scan19 3596310901 0 = true := by decide +kernel
private theorem ok_3596310901_5 : scan19 3596310901 5 = true := by decide +kernel
private theorem ok_3596310901_7 : scan19 3596310901 7 = true := by decide +kernel
private theorem ok_3596310901_10 : scan19 3596310901 10 = true := by decide +kernel
private theorem ok_3596310901_14 : scan19 3596310901 14 = true := by decide +kernel
private theorem ok_3596310901_15 : scan19 3596310901 15 = true := by decide +kernel
private theorem ok_3596310901_16 : scan19 3596310901 16 = true := by decide +kernel
private theorem ok_3596310901 : scan restMasks prefixMod 3596310901 = true := by
  apply scan_of_t19 3596310901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3596310901_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3596310901_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3596310901_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3596310901_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3596310901_14
  · exact ok_3596310901_15
  · exact ok_3596310901_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3621929221_1 : scan19 3621929221 1 = true := by decide +kernel
private theorem ok_3621929221_2 : scan19 3621929221 2 = true := by decide +kernel
private theorem ok_3621929221_3 : scan19 3621929221 3 = true := by decide +kernel
private theorem ok_3621929221_6 : scan19 3621929221 6 = true := by decide +kernel
private theorem ok_3621929221_11 : scan19 3621929221 11 = true := by decide +kernel
private theorem ok_3621929221_13 : scan19 3621929221 13 = true := by decide +kernel
private theorem ok_3621929221_16 : scan19 3621929221 16 = true := by decide +kernel
private theorem ok_3621929221 : scan restMasks prefixMod 3621929221 = true := by
  apply scan_of_t19 3621929221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3621929221_1
  · exact ok_3621929221_2
  · exact ok_3621929221_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3621929221_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3621929221_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3621929221_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3621929221_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3666761281_2 : scan19 3666761281 2 = true := by decide +kernel
private theorem ok_3666761281_3 : scan19 3666761281 3 = true := by decide +kernel
private theorem ok_3666761281_4 : scan19 3666761281 4 = true := by decide +kernel
private theorem ok_3666761281_7 : scan19 3666761281 7 = true := by decide +kernel
private theorem ok_3666761281_12 : scan19 3666761281 12 = true := by decide +kernel
private theorem ok_3666761281_14 : scan19 3666761281 14 = true := by decide +kernel
private theorem ok_3666761281_17 : scan19 3666761281 17 = true := by decide +kernel
private theorem ok_3666761281 : scan restMasks prefixMod 3666761281 = true := by
  apply scan_of_t19 3666761281
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3666761281_2
  · exact ok_3666761281_3
  · exact ok_3666761281_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3666761281_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3666761281_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3666761281_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3666761281_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3692379601_1 : scan19 3692379601 1 = true := by decide +kernel
private theorem ok_3692379601_4 : scan19 3692379601 4 = true := by decide +kernel
private theorem ok_3692379601_8 : scan19 3692379601 8 = true := by decide +kernel
private theorem ok_3692379601_9 : scan19 3692379601 9 = true := by decide +kernel
private theorem ok_3692379601_10 : scan19 3692379601 10 = true := by decide +kernel
private theorem ok_3692379601_13 : scan19 3692379601 13 = true := by decide +kernel
private theorem ok_3692379601_18 : scan19 3692379601 18 = true := by decide +kernel
private theorem ok_3692379601 : scan restMasks prefixMod 3692379601 = true := by
  apply scan_of_t19 3692379601
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3692379601_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3692379601_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3692379601_8
  · exact ok_3692379601_9
  · exact ok_3692379601_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3692379601_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3692379601_18
private theorem ok_3700454941_0 : scan19 3700454941 0 = true := by decide +kernel
private theorem ok_3700454941_3 : scan19 3700454941 3 = true := by decide +kernel
private theorem ok_3700454941_7 : scan19 3700454941 7 = true := by decide +kernel
private theorem ok_3700454941_8 : scan19 3700454941 8 = true := by decide +kernel
private theorem ok_3700454941_9 : scan19 3700454941 9 = true := by decide +kernel
private theorem ok_3700454941_12 : scan19 3700454941 12 = true := by decide +kernel
private theorem ok_3700454941_17 : scan19 3700454941 17 = true := by decide +kernel
private theorem ok_3700454941 : scan restMasks prefixMod 3700454941 = true := by
  apply scan_of_t19 3700454941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3700454941_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3700454941_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3700454941_7
  · exact ok_3700454941_8
  · exact ok_3700454941_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3700454941_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3700454941_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3714656401_0 : scan19 3714656401 0 = true := by decide +kernel
private theorem ok_3714656401_1 : scan19 3714656401 1 = true := by decide +kernel
private theorem ok_3714656401_2 : scan19 3714656401 2 = true := by decide +kernel
private theorem ok_3714656401_5 : scan19 3714656401 5 = true := by decide +kernel
private theorem ok_3714656401_10 : scan19 3714656401 10 = true := by decide +kernel
private theorem ok_3714656401_12 : scan19 3714656401 12 = true := by decide +kernel
private theorem ok_3714656401_15 : scan19 3714656401 15 = true := by decide +kernel
private theorem ok_3714656401 : scan restMasks prefixMod 3714656401 = true := by
  apply scan_of_t19 3714656401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3714656401_0
  · exact ok_3714656401_1
  · exact ok_3714656401_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3714656401_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3714656401_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3714656401_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3714656401_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3727465561_3 : scan19 3727465561 3 = true := by decide +kernel
private theorem ok_3727465561_4 : scan19 3727465561 4 = true := by decide +kernel
private theorem ok_3727465561_5 : scan19 3727465561 5 = true := by decide +kernel
private theorem ok_3727465561_8 : scan19 3727465561 8 = true := by decide +kernel
private theorem ok_3727465561_13 : scan19 3727465561 13 = true := by decide +kernel
private theorem ok_3727465561_15 : scan19 3727465561 15 = true := by decide +kernel
private theorem ok_3727465561_18 : scan19 3727465561 18 = true := by decide +kernel
private theorem ok_3727465561 : scan restMasks prefixMod 3727465561 = true := by
  apply scan_of_t19 3727465561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3727465561_3
  · exact ok_3727465561_4
  · exact ok_3727465561_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3727465561_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3727465561_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3727465561_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3727465561_18
private theorem ok_3737211661_0 : scan19 3737211661 0 = true := by decide +kernel
private theorem ok_3737211661_2 : scan19 3737211661 2 = true := by decide +kernel
private theorem ok_3737211661_5 : scan19 3737211661 5 = true := by decide +kernel
private theorem ok_3737211661_9 : scan19 3737211661 9 = true := by decide +kernel
private theorem ok_3737211661_10 : scan19 3737211661 10 = true := by decide +kernel
private theorem ok_3737211661_11 : scan19 3737211661 11 = true := by decide +kernel
private theorem ok_3737211661_14 : scan19 3737211661 14 = true := by decide +kernel
private theorem ok_3737211661 : scan restMasks prefixMod 3737211661 = true := by
  apply scan_of_t19 3737211661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3737211661_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3737211661_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3737211661_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3737211661_9
  · exact ok_3737211661_10
  · exact ok_3737211661_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3737211661_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3739439341_3 : scan19 3739439341 3 = true := by decide +kernel
private theorem ok_3739439341_5 : scan19 3739439341 5 = true := by decide +kernel
private theorem ok_3739439341_8 : scan19 3739439341 8 = true := by decide +kernel
private theorem ok_3739439341_12 : scan19 3739439341 12 = true := by decide +kernel
private theorem ok_3739439341_13 : scan19 3739439341 13 = true := by decide +kernel
private theorem ok_3739439341_14 : scan19 3739439341 14 = true := by decide +kernel
private theorem ok_3739439341_17 : scan19 3739439341 17 = true := by decide +kernel
private theorem ok_3739439341 : scan restMasks prefixMod 3739439341 = true := by
  apply scan_of_t19 3739439341
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3739439341_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3739439341_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3739439341_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3739439341_12
  · exact ok_3739439341_13
  · exact ok_3739439341_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3739439341_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3740274721_2 : scan19 3740274721 2 = true := by decide +kernel
private theorem ok_3740274721_6 : scan19 3740274721 6 = true := by decide +kernel
private theorem ok_3740274721_7 : scan19 3740274721 7 = true := by decide +kernel
private theorem ok_3740274721_8 : scan19 3740274721 8 = true := by decide +kernel
private theorem ok_3740274721_11 : scan19 3740274721 11 = true := by decide +kernel
private theorem ok_3740274721_16 : scan19 3740274721 16 = true := by decide +kernel
private theorem ok_3740274721_18 : scan19 3740274721 18 = true := by decide +kernel
private theorem ok_3740274721 : scan restMasks prefixMod 3740274721 = true := by
  apply scan_of_t19 3740274721
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3740274721_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3740274721_6
  · exact ok_3740274721_7
  · exact ok_3740274721_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3740274721_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3740274721_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3740274721_18
private theorem ok_3756425401_0 : scan19 3756425401 0 = true := by decide +kernel
private theorem ok_3756425401_4 : scan19 3756425401 4 = true := by decide +kernel
private theorem ok_3756425401_5 : scan19 3756425401 5 = true := by decide +kernel
private theorem ok_3756425401_6 : scan19 3756425401 6 = true := by decide +kernel
private theorem ok_3756425401_9 : scan19 3756425401 9 = true := by decide +kernel
private theorem ok_3756425401_14 : scan19 3756425401 14 = true := by decide +kernel
private theorem ok_3756425401_16 : scan19 3756425401 16 = true := by decide +kernel
private theorem ok_3756425401 : scan restMasks prefixMod 3756425401 = true := by
  apply scan_of_t19 3756425401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3756425401_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3756425401_4
  · exact ok_3756425401_5
  · exact ok_3756425401_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3756425401_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3756425401_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3756425401_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3784271401_4 : scan19 3784271401 4 = true := by decide +kernel
private theorem ok_3784271401_6 : scan19 3784271401 6 = true := by decide +kernel
private theorem ok_3784271401_9 : scan19 3784271401 9 = true := by decide +kernel
private theorem ok_3784271401_13 : scan19 3784271401 13 = true := by decide +kernel
private theorem ok_3784271401_14 : scan19 3784271401 14 = true := by decide +kernel
private theorem ok_3784271401_15 : scan19 3784271401 15 = true := by decide +kernel
private theorem ok_3784271401_18 : scan19 3784271401 18 = true := by decide +kernel
private theorem ok_3784271401 : scan restMasks prefixMod 3784271401 = true := by
  apply scan_of_t19 3784271401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3784271401_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3784271401_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3784271401_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3784271401_13
  · exact ok_3784271401_14
  · exact ok_3784271401_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3784271401_18
private theorem ok_3807662041_2 : scan19 3807662041 2 = true := by decide +kernel
private theorem ok_3807662041_7 : scan19 3807662041 7 = true := by decide +kernel
private theorem ok_3807662041_9 : scan19 3807662041 9 = true := by decide +kernel
private theorem ok_3807662041_12 : scan19 3807662041 12 = true := by decide +kernel
private theorem ok_3807662041_16 : scan19 3807662041 16 = true := by decide +kernel
private theorem ok_3807662041_17 : scan19 3807662041 17 = true := by decide +kernel
private theorem ok_3807662041_18 : scan19 3807662041 18 = true := by decide +kernel
private theorem ok_3807662041 : scan restMasks prefixMod 3807662041 = true := by
  apply scan_of_t19 3807662041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3807662041_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3807662041_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3807662041_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3807662041_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3807662041_16
  · exact ok_3807662041_17
  · exact ok_3807662041_18
private theorem ok_3816294301_2 : scan19 3816294301 2 = true := by decide +kernel
private theorem ok_3816294301_4 : scan19 3816294301 4 = true := by decide +kernel
private theorem ok_3816294301_7 : scan19 3816294301 7 = true := by decide +kernel
private theorem ok_3816294301_11 : scan19 3816294301 11 = true := by decide +kernel
private theorem ok_3816294301_12 : scan19 3816294301 12 = true := by decide +kernel
private theorem ok_3816294301_13 : scan19 3816294301 13 = true := by decide +kernel
private theorem ok_3816294301_16 : scan19 3816294301 16 = true := by decide +kernel
private theorem ok_3816294301 : scan restMasks prefixMod 3816294301 = true := by
  apply scan_of_t19 3816294301
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3816294301_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3816294301_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3816294301_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3816294301_11
  · exact ok_3816294301_12
  · exact ok_3816294301_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3816294301_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3880340101_0 : scan19 3880340101 0 = true := by decide +kernel
private theorem ok_3880340101_3 : scan19 3880340101 3 = true := by decide +kernel
private theorem ok_3880340101_7 : scan19 3880340101 7 = true := by decide +kernel
private theorem ok_3880340101_8 : scan19 3880340101 8 = true := by decide +kernel
private theorem ok_3880340101_9 : scan19 3880340101 9 = true := by decide +kernel
private theorem ok_3880340101_12 : scan19 3880340101 12 = true := by decide +kernel
private theorem ok_3880340101_17 : scan19 3880340101 17 = true := by decide +kernel
private theorem ok_3880340101 : scan restMasks prefixMod 3880340101 = true := by
  apply scan_of_t19 3880340101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3880340101_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3880340101_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3880340101_7
  · exact ok_3880340101_8
  · exact ok_3880340101_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3880340101_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3880340101_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3897326161_0 : scan19 3897326161 0 = true := by decide +kernel
private theorem ok_3897326161_1 : scan19 3897326161 1 = true := by decide +kernel
private theorem ok_3897326161_4 : scan19 3897326161 4 = true := by decide +kernel
private theorem ok_3897326161_9 : scan19 3897326161 9 = true := by decide +kernel
private theorem ok_3897326161_11 : scan19 3897326161 11 = true := by decide +kernel
private theorem ok_3897326161_14 : scan19 3897326161 14 = true := by decide +kernel
private theorem ok_3897326161_18 : scan19 3897326161 18 = true := by decide +kernel
private theorem ok_3897326161 : scan restMasks prefixMod 3897326161 = true := by
  apply scan_of_t19 3897326161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3897326161_0
  · exact ok_3897326161_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3897326161_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3897326161_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3897326161_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3897326161_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3897326161_18
private theorem ok_3913198381_0 : scan19 3913198381 0 = true := by decide +kernel
private theorem ok_3913198381_1 : scan19 3913198381 1 = true := by decide +kernel
private theorem ok_3913198381_4 : scan19 3913198381 4 = true := by decide +kernel
private theorem ok_3913198381_9 : scan19 3913198381 9 = true := by decide +kernel
private theorem ok_3913198381_11 : scan19 3913198381 11 = true := by decide +kernel
private theorem ok_3913198381_14 : scan19 3913198381 14 = true := by decide +kernel
private theorem ok_3913198381_18 : scan19 3913198381 18 = true := by decide +kernel
private theorem ok_3913198381 : scan restMasks prefixMod 3913198381 = true := by
  apply scan_of_t19 3913198381
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3913198381_0
  · exact ok_3913198381_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3913198381_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3913198381_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3913198381_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3913198381_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3913198381_18
private theorem ok_3925172161_1 : scan19 3925172161 1 = true := by decide +kernel
private theorem ok_3925172161_4 : scan19 3925172161 4 = true := by decide +kernel
private theorem ok_3925172161_8 : scan19 3925172161 8 = true := by decide +kernel
private theorem ok_3925172161_9 : scan19 3925172161 9 = true := by decide +kernel
private theorem ok_3925172161_10 : scan19 3925172161 10 = true := by decide +kernel
private theorem ok_3925172161_13 : scan19 3925172161 13 = true := by decide +kernel
private theorem ok_3925172161_18 : scan19 3925172161 18 = true := by decide +kernel
private theorem ok_3925172161 : scan restMasks prefixMod 3925172161 = true := by
  apply scan_of_t19 3925172161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3925172161_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3925172161_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3925172161_8
  · exact ok_3925172161_9
  · exact ok_3925172161_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3925172161_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3925172161_18
private theorem ok_3931019821_0 : scan19 3931019821 0 = true := by decide +kernel
private theorem ok_3931019821_4 : scan19 3931019821 4 = true := by decide +kernel
private theorem ok_3931019821_5 : scan19 3931019821 5 = true := by decide +kernel
private theorem ok_3931019821_6 : scan19 3931019821 6 = true := by decide +kernel
private theorem ok_3931019821_9 : scan19 3931019821 9 = true := by decide +kernel
private theorem ok_3931019821_14 : scan19 3931019821 14 = true := by decide +kernel
private theorem ok_3931019821_16 : scan19 3931019821 16 = true := by decide +kernel
private theorem ok_3931019821 : scan restMasks prefixMod 3931019821 = true := by
  apply scan_of_t19 3931019821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3931019821_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3931019821_4
  · exact ok_3931019821_5
  · exact ok_3931019821_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3931019821_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3931019821_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3931019821_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3931576741_0 : scan19 3931576741 0 = true := by decide +kernel
private theorem ok_3931576741_1 : scan19 3931576741 1 = true := by decide +kernel
private theorem ok_3931576741_2 : scan19 3931576741 2 = true := by decide +kernel
private theorem ok_3931576741_5 : scan19 3931576741 5 = true := by decide +kernel
private theorem ok_3931576741_10 : scan19 3931576741 10 = true := by decide +kernel
private theorem ok_3931576741_12 : scan19 3931576741 12 = true := by decide +kernel
private theorem ok_3931576741_15 : scan19 3931576741 15 = true := by decide +kernel
private theorem ok_3931576741 : scan restMasks prefixMod 3931576741 = true := by
  apply scan_of_t19 3931576741
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3931576741_0
  · exact ok_3931576741_1
  · exact ok_3931576741_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3931576741_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3931576741_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3931576741_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3931576741_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3942158221_0 : scan19 3942158221 0 = true := by decide +kernel
private theorem ok_3942158221_1 : scan19 3942158221 1 = true := by decide +kernel
private theorem ok_3942158221_2 : scan19 3942158221 2 = true := by decide +kernel
private theorem ok_3942158221_5 : scan19 3942158221 5 = true := by decide +kernel
private theorem ok_3942158221_10 : scan19 3942158221 10 = true := by decide +kernel
private theorem ok_3942158221_12 : scan19 3942158221 12 = true := by decide +kernel
private theorem ok_3942158221_15 : scan19 3942158221 15 = true := by decide +kernel
private theorem ok_3942158221 : scan restMasks prefixMod 3942158221 = true := by
  apply scan_of_t19 3942158221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_3942158221_0
  · exact ok_3942158221_1
  · exact ok_3942158221_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3942158221_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3942158221_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3942158221_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3942158221_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_3967776541_2 : scan19 3967776541 2 = true := by decide +kernel
private theorem ok_3967776541_6 : scan19 3967776541 6 = true := by decide +kernel
private theorem ok_3967776541_7 : scan19 3967776541 7 = true := by decide +kernel
private theorem ok_3967776541_8 : scan19 3967776541 8 = true := by decide +kernel
private theorem ok_3967776541_11 : scan19 3967776541 11 = true := by decide +kernel
private theorem ok_3967776541_16 : scan19 3967776541 16 = true := by decide +kernel
private theorem ok_3967776541_18 : scan19 3967776541 18 = true := by decide +kernel
private theorem ok_3967776541 : scan restMasks prefixMod 3967776541 = true := by
  apply scan_of_t19 3967776541
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3967776541_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3967776541_6
  · exact ok_3967776541_7
  · exact ok_3967776541_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3967776541_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3967776541_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_3967776541_18

def shardList09 : List ℕ := [3565958761,3580160221,3596310901,3621929221,3666761281,3692379601,3700454941,3714656401,3727465561,3737211661,3739439341,3740274721,3756425401,3784271401,3807662041,3816294301,3880340101,3897326161,3913198381,3925172161,3931019821,3931576741,3942158221,3967776541]
theorem shard09_ok : shardList09.all (scan restMasks prefixMod) = true := by
  simp only [shardList09, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_3565958761, ok_3580160221, ok_3596310901, ok_3621929221, ok_3666761281, ok_3692379601, ok_3700454941, ok_3714656401, ok_3727465561, ok_3737211661, ok_3739439341, ok_3740274721, ok_3756425401, ok_3784271401, ok_3807662041, ok_3816294301, ok_3880340101, ok_3897326161, ok_3913198381, ok_3925172161, ok_3931019821, ok_3931576741, ok_3942158221, ok_3967776541⟩

end SierpinskiBitmapRange19
