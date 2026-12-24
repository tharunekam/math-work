import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard11 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_4463992261_0 : scan19 4463992261 0 = true := by decide +kernel
private theorem ok_4463992261_5 : scan19 4463992261 5 = true := by decide +kernel
private theorem ok_4463992261_7 : scan19 4463992261 7 = true := by decide +kernel
private theorem ok_4463992261_10 : scan19 4463992261 10 = true := by decide +kernel
private theorem ok_4463992261_14 : scan19 4463992261 14 = true := by decide +kernel
private theorem ok_4463992261_15 : scan19 4463992261 15 = true := by decide +kernel
private theorem ok_4463992261_16 : scan19 4463992261 16 = true := by decide +kernel
private theorem ok_4463992261 : scan restMasks prefixMod 4463992261 = true := by
  apply scan_of_t19 4463992261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4463992261_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4463992261_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4463992261_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4463992261_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4463992261_14
  · exact ok_4463992261_15
  · exact ok_4463992261_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4470396841_2 : scan19 4470396841 2 = true := by decide +kernel
private theorem ok_4470396841_6 : scan19 4470396841 6 = true := by decide +kernel
private theorem ok_4470396841_7 : scan19 4470396841 7 = true := by decide +kernel
private theorem ok_4470396841_8 : scan19 4470396841 8 = true := by decide +kernel
private theorem ok_4470396841_11 : scan19 4470396841 11 = true := by decide +kernel
private theorem ok_4470396841_16 : scan19 4470396841 16 = true := by decide +kernel
private theorem ok_4470396841_18 : scan19 4470396841 18 = true := by decide +kernel
private theorem ok_4470396841 : scan restMasks prefixMod 4470396841 = true := by
  apply scan_of_t19 4470396841
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4470396841_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4470396841_6
  · exact ok_4470396841_7
  · exact ok_4470396841_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4470396841_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4470396841_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4470396841_18
private theorem ok_4481813701_0 : scan19 4481813701 0 = true := by decide +kernel
private theorem ok_4481813701_1 : scan19 4481813701 1 = true := by decide +kernel
private theorem ok_4481813701_2 : scan19 4481813701 2 = true := by decide +kernel
private theorem ok_4481813701_5 : scan19 4481813701 5 = true := by decide +kernel
private theorem ok_4481813701_10 : scan19 4481813701 10 = true := by decide +kernel
private theorem ok_4481813701_12 : scan19 4481813701 12 = true := by decide +kernel
private theorem ok_4481813701_15 : scan19 4481813701 15 = true := by decide +kernel
private theorem ok_4481813701 : scan restMasks prefixMod 4481813701 = true := by
  apply scan_of_t19 4481813701
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4481813701_0
  · exact ok_4481813701_1
  · exact ok_4481813701_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4481813701_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4481813701_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4481813701_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4481813701_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4482370621_1 : scan19 4482370621 1 = true := by decide +kernel
private theorem ok_4482370621_6 : scan19 4482370621 6 = true := by decide +kernel
private theorem ok_4482370621_8 : scan19 4482370621 8 = true := by decide +kernel
private theorem ok_4482370621_11 : scan19 4482370621 11 = true := by decide +kernel
private theorem ok_4482370621_15 : scan19 4482370621 15 = true := by decide +kernel
private theorem ok_4482370621_16 : scan19 4482370621 16 = true := by decide +kernel
private theorem ok_4482370621_17 : scan19 4482370621 17 = true := by decide +kernel
private theorem ok_4482370621 : scan restMasks prefixMod 4482370621 = true := by
  apply scan_of_t19 4482370621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4482370621_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4482370621_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4482370621_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4482370621_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4482370621_15
  · exact ok_4482370621_16
  · exact ok_4482370621_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4494622861_3 : scan19 4494622861 3 = true := by decide +kernel
private theorem ok_4494622861_4 : scan19 4494622861 4 = true := by decide +kernel
private theorem ok_4494622861_5 : scan19 4494622861 5 = true := by decide +kernel
private theorem ok_4494622861_8 : scan19 4494622861 8 = true := by decide +kernel
private theorem ok_4494622861_13 : scan19 4494622861 13 = true := by decide +kernel
private theorem ok_4494622861_15 : scan19 4494622861 15 = true := by decide +kernel
private theorem ok_4494622861_18 : scan19 4494622861 18 = true := by decide +kernel
private theorem ok_4494622861 : scan restMasks prefixMod 4494622861 = true := by
  apply scan_of_t19 4494622861
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4494622861_3
  · exact ok_4494622861_4
  · exact ok_4494622861_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4494622861_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4494622861_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4494622861_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4494622861_18
private theorem ok_4507988941_2 : scan19 4507988941 2 = true := by decide +kernel
private theorem ok_4507988941_3 : scan19 4507988941 3 = true := by decide +kernel
private theorem ok_4507988941_4 : scan19 4507988941 4 = true := by decide +kernel
private theorem ok_4507988941_7 : scan19 4507988941 7 = true := by decide +kernel
private theorem ok_4507988941_12 : scan19 4507988941 12 = true := by decide +kernel
private theorem ok_4507988941_14 : scan19 4507988941 14 = true := by decide +kernel
private theorem ok_4507988941_17 : scan19 4507988941 17 = true := by decide +kernel
private theorem ok_4507988941 : scan restMasks prefixMod 4507988941 = true := by
  apply scan_of_t19 4507988941
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4507988941_2
  · exact ok_4507988941_3
  · exact ok_4507988941_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4507988941_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4507988941_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4507988941_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4507988941_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4550593321_0 : scan19 4550593321 0 = true := by decide +kernel
private theorem ok_4550593321_1 : scan19 4550593321 1 = true := by decide +kernel
private theorem ok_4550593321_2 : scan19 4550593321 2 = true := by decide +kernel
private theorem ok_4550593321_5 : scan19 4550593321 5 = true := by decide +kernel
private theorem ok_4550593321_10 : scan19 4550593321 10 = true := by decide +kernel
private theorem ok_4550593321_12 : scan19 4550593321 12 = true := by decide +kernel
private theorem ok_4550593321_15 : scan19 4550593321 15 = true := by decide +kernel
private theorem ok_4550593321 : scan restMasks prefixMod 4550593321 = true := by
  apply scan_of_t19 4550593321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4550593321_0
  · exact ok_4550593321_1
  · exact ok_4550593321_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4550593321_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4550593321_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4550593321_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4550593321_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4552821001_3 : scan19 4552821001 3 = true := by decide +kernel
private theorem ok_4552821001_4 : scan19 4552821001 4 = true := by decide +kernel
private theorem ok_4552821001_5 : scan19 4552821001 5 = true := by decide +kernel
private theorem ok_4552821001_8 : scan19 4552821001 8 = true := by decide +kernel
private theorem ok_4552821001_13 : scan19 4552821001 13 = true := by decide +kernel
private theorem ok_4552821001_15 : scan19 4552821001 15 = true := by decide +kernel
private theorem ok_4552821001_18 : scan19 4552821001 18 = true := by decide +kernel
private theorem ok_4552821001 : scan restMasks prefixMod 4552821001 = true := by
  apply scan_of_t19 4552821001
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4552821001_3
  · exact ok_4552821001_4
  · exact ok_4552821001_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4552821001_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4552821001_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4552821001_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4552821001_18
private theorem ok_4558668661_0 : scan19 4558668661 0 = true := by decide +kernel
private theorem ok_4558668661_1 : scan19 4558668661 1 = true := by decide +kernel
private theorem ok_4558668661_4 : scan19 4558668661 4 = true := by decide +kernel
private theorem ok_4558668661_9 : scan19 4558668661 9 = true := by decide +kernel
private theorem ok_4558668661_11 : scan19 4558668661 11 = true := by decide +kernel
private theorem ok_4558668661_14 : scan19 4558668661 14 = true := by decide +kernel
private theorem ok_4558668661_18 : scan19 4558668661 18 = true := by decide +kernel
private theorem ok_4558668661 : scan restMasks prefixMod 4558668661 = true := by
  apply scan_of_t19 4558668661
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4558668661_0
  · exact ok_4558668661_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4558668661_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4558668661_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4558668661_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4558668661_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4558668661_18
private theorem ok_4603500721_0 : scan19 4603500721 0 = true := by decide +kernel
private theorem ok_4603500721_1 : scan19 4603500721 1 = true := by decide +kernel
private theorem ok_4603500721_2 : scan19 4603500721 2 = true := by decide +kernel
private theorem ok_4603500721_5 : scan19 4603500721 5 = true := by decide +kernel
private theorem ok_4603500721_10 : scan19 4603500721 10 = true := by decide +kernel
private theorem ok_4603500721_12 : scan19 4603500721 12 = true := by decide +kernel
private theorem ok_4603500721_15 : scan19 4603500721 15 = true := by decide +kernel
private theorem ok_4603500721 : scan restMasks prefixMod 4603500721 = true := by
  apply scan_of_t19 4603500721
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4603500721_0
  · exact ok_4603500721_1
  · exact ok_4603500721_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4603500721_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4603500721_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4603500721_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4603500721_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4609905301_2 : scan19 4609905301 2 = true := by decide +kernel
private theorem ok_4609905301_4 : scan19 4609905301 4 = true := by decide +kernel
private theorem ok_4609905301_7 : scan19 4609905301 7 = true := by decide +kernel
private theorem ok_4609905301_11 : scan19 4609905301 11 = true := by decide +kernel
private theorem ok_4609905301_12 : scan19 4609905301 12 = true := by decide +kernel
private theorem ok_4609905301_13 : scan19 4609905301 13 = true := by decide +kernel
private theorem ok_4609905301_16 : scan19 4609905301 16 = true := by decide +kernel
private theorem ok_4609905301 : scan restMasks prefixMod 4609905301 = true := by
  apply scan_of_t19 4609905301
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4609905301_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4609905301_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4609905301_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4609905301_11
  · exact ok_4609905301_12
  · exact ok_4609905301_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4609905301_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4623271381_1 : scan19 4623271381 1 = true := by decide +kernel
private theorem ok_4623271381_3 : scan19 4623271381 3 = true := by decide +kernel
private theorem ok_4623271381_6 : scan19 4623271381 6 = true := by decide +kernel
private theorem ok_4623271381_10 : scan19 4623271381 10 = true := by decide +kernel
private theorem ok_4623271381_11 : scan19 4623271381 11 = true := by decide +kernel
private theorem ok_4623271381_12 : scan19 4623271381 12 = true := by decide +kernel
private theorem ok_4623271381_15 : scan19 4623271381 15 = true := by decide +kernel
private theorem ok_4623271381 : scan restMasks prefixMod 4623271381 = true := by
  apply scan_of_t19 4623271381
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4623271381_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4623271381_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4623271381_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4623271381_10
  · exact ok_4623271381_11
  · exact ok_4623271381_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4623271381_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4667546521_1 : scan19 4667546521 1 = true := by decide +kernel
private theorem ok_4667546521_6 : scan19 4667546521 6 = true := by decide +kernel
private theorem ok_4667546521_8 : scan19 4667546521 8 = true := by decide +kernel
private theorem ok_4667546521_11 : scan19 4667546521 11 = true := by decide +kernel
private theorem ok_4667546521_15 : scan19 4667546521 15 = true := by decide +kernel
private theorem ok_4667546521_16 : scan19 4667546521 16 = true := by decide +kernel
private theorem ok_4667546521_17 : scan19 4667546521 17 = true := by decide +kernel
private theorem ok_4667546521 : scan restMasks prefixMod 4667546521 = true := by
  apply scan_of_t19 4667546521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4667546521_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4667546521_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4667546521_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4667546521_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4667546521_15
  · exact ok_4667546521_16
  · exact ok_4667546521_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4673951101_0 : scan19 4673951101 0 = true := by decide +kernel
private theorem ok_4673951101_3 : scan19 4673951101 3 = true := by decide +kernel
private theorem ok_4673951101_7 : scan19 4673951101 7 = true := by decide +kernel
private theorem ok_4673951101_8 : scan19 4673951101 8 = true := by decide +kernel
private theorem ok_4673951101_9 : scan19 4673951101 9 = true := by decide +kernel
private theorem ok_4673951101_12 : scan19 4673951101 12 = true := by decide +kernel
private theorem ok_4673951101_17 : scan19 4673951101 17 = true := by decide +kernel
private theorem ok_4673951101 : scan restMasks prefixMod 4673951101 = true := by
  apply scan_of_t19 4673951101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4673951101_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4673951101_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4673951101_7
  · exact ok_4673951101_8
  · exact ok_4673951101_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4673951101_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4673951101_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4693721761_0 : scan19 4693721761 0 = true := by decide +kernel
private theorem ok_4693721761_3 : scan19 4693721761 3 = true := by decide +kernel
private theorem ok_4693721761_8 : scan19 4693721761 8 = true := by decide +kernel
private theorem ok_4693721761_10 : scan19 4693721761 10 = true := by decide +kernel
private theorem ok_4693721761_13 : scan19 4693721761 13 = true := by decide +kernel
private theorem ok_4693721761_17 : scan19 4693721761 17 = true := by decide +kernel
private theorem ok_4693721761_18 : scan19 4693721761 18 = true := by decide +kernel
private theorem ok_4693721761 : scan restMasks prefixMod 4693721761 = true := by
  apply scan_of_t19 4693721761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4693721761_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4693721761_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4693721761_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4693721761_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4693721761_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4693721761_17
  · exact ok_4693721761_18
private theorem ok_4694557141_2 : scan19 4694557141 2 = true := by decide +kernel
private theorem ok_4694557141_4 : scan19 4694557141 4 = true := by decide +kernel
private theorem ok_4694557141_7 : scan19 4694557141 7 = true := by decide +kernel
private theorem ok_4694557141_11 : scan19 4694557141 11 = true := by decide +kernel
private theorem ok_4694557141_12 : scan19 4694557141 12 = true := by decide +kernel
private theorem ok_4694557141_13 : scan19 4694557141 13 = true := by decide +kernel
private theorem ok_4694557141_16 : scan19 4694557141 16 = true := by decide +kernel
private theorem ok_4694557141 : scan restMasks prefixMod 4694557141 = true := by
  apply scan_of_t19 4694557141
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4694557141_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4694557141_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4694557141_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4694557141_11
  · exact ok_4694557141_12
  · exact ok_4694557141_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4694557141_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4744401481_0 : scan19 4744401481 0 = true := by decide +kernel
private theorem ok_4744401481_5 : scan19 4744401481 5 = true := by decide +kernel
private theorem ok_4744401481_7 : scan19 4744401481 7 = true := by decide +kernel
private theorem ok_4744401481_10 : scan19 4744401481 10 = true := by decide +kernel
private theorem ok_4744401481_14 : scan19 4744401481 14 = true := by decide +kernel
private theorem ok_4744401481_15 : scan19 4744401481 15 = true := by decide +kernel
private theorem ok_4744401481_16 : scan19 4744401481 16 = true := by decide +kernel
private theorem ok_4744401481 : scan restMasks prefixMod 4744401481 = true := by
  apply scan_of_t19 4744401481
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4744401481_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4744401481_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4744401481_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4744401481_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4744401481_14
  · exact ok_4744401481_15
  · exact ok_4744401481_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4757767561_4 : scan19 4757767561 4 = true := by decide +kernel
private theorem ok_4757767561_6 : scan19 4757767561 6 = true := by decide +kernel
private theorem ok_4757767561_9 : scan19 4757767561 9 = true := by decide +kernel
private theorem ok_4757767561_13 : scan19 4757767561 13 = true := by decide +kernel
private theorem ok_4757767561_14 : scan19 4757767561 14 = true := by decide +kernel
private theorem ok_4757767561_15 : scan19 4757767561 15 = true := by decide +kernel
private theorem ok_4757767561_18 : scan19 4757767561 18 = true := by decide +kernel
private theorem ok_4757767561 : scan restMasks prefixMod 4757767561 = true := by
  apply scan_of_t19 4757767561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4757767561_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4757767561_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4757767561_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4757767561_13
  · exact ok_4757767561_14
  · exact ok_4757767561_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4757767561_18
private theorem ok_4771412101_1 : scan19 4771412101 1 = true := by decide +kernel
private theorem ok_4771412101_3 : scan19 4771412101 3 = true := by decide +kernel
private theorem ok_4771412101_6 : scan19 4771412101 6 = true := by decide +kernel
private theorem ok_4771412101_10 : scan19 4771412101 10 = true := by decide +kernel
private theorem ok_4771412101_11 : scan19 4771412101 11 = true := by decide +kernel
private theorem ok_4771412101_12 : scan19 4771412101 12 = true := by decide +kernel
private theorem ok_4771412101_15 : scan19 4771412101 15 = true := by decide +kernel
private theorem ok_4771412101 : scan restMasks prefixMod 4771412101 = true := by
  apply scan_of_t19 4771412101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4771412101_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4771412101_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4771412101_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4771412101_10
  · exact ok_4771412101_11
  · exact ok_4771412101_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4771412101_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4781158201_2 : scan19 4781158201 2 = true := by decide +kernel
private theorem ok_4781158201_7 : scan19 4781158201 7 = true := by decide +kernel
private theorem ok_4781158201_9 : scan19 4781158201 9 = true := by decide +kernel
private theorem ok_4781158201_12 : scan19 4781158201 12 = true := by decide +kernel
private theorem ok_4781158201_16 : scan19 4781158201 16 = true := by decide +kernel
private theorem ok_4781158201_17 : scan19 4781158201 17 = true := by decide +kernel
private theorem ok_4781158201_18 : scan19 4781158201 18 = true := by decide +kernel
private theorem ok_4781158201 : scan restMasks prefixMod 4781158201 = true := by
  apply scan_of_t19 4781158201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4781158201_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4781158201_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4781158201_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4781158201_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4781158201_16
  · exact ok_4781158201_17
  · exact ok_4781158201_18
private theorem ok_4783385881_0 : scan19 4783385881 0 = true := by decide +kernel
private theorem ok_4783385881_1 : scan19 4783385881 1 = true := by decide +kernel
private theorem ok_4783385881_2 : scan19 4783385881 2 = true := by decide +kernel
private theorem ok_4783385881_5 : scan19 4783385881 5 = true := by decide +kernel
private theorem ok_4783385881_10 : scan19 4783385881 10 = true := by decide +kernel
private theorem ok_4783385881_12 : scan19 4783385881 12 = true := by decide +kernel
private theorem ok_4783385881_15 : scan19 4783385881 15 = true := by decide +kernel
private theorem ok_4783385881 : scan restMasks prefixMod 4783385881 = true := by
  apply scan_of_t19 4783385881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4783385881_0
  · exact ok_4783385881_1
  · exact ok_4783385881_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4783385881_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4783385881_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4783385881_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4783385881_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4814851861_2 : scan19 4814851861 2 = true := by decide +kernel
private theorem ok_4814851861_3 : scan19 4814851861 3 = true := by decide +kernel
private theorem ok_4814851861_4 : scan19 4814851861 4 = true := by decide +kernel
private theorem ok_4814851861_7 : scan19 4814851861 7 = true := by decide +kernel
private theorem ok_4814851861_12 : scan19 4814851861 12 = true := by decide +kernel
private theorem ok_4814851861_14 : scan19 4814851861 14 = true := by decide +kernel
private theorem ok_4814851861_17 : scan19 4814851861 17 = true := by decide +kernel
private theorem ok_4814851861 : scan restMasks prefixMod 4814851861 = true := by
  apply scan_of_t19 4814851861
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4814851861_2
  · exact ok_4814851861_3
  · exact ok_4814851861_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4814851861_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4814851861_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4814851861_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4814851861_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_4825990261_0 : scan19 4825990261 0 = true := by decide +kernel
private theorem ok_4825990261_3 : scan19 4825990261 3 = true := by decide +kernel
private theorem ok_4825990261_8 : scan19 4825990261 8 = true := by decide +kernel
private theorem ok_4825990261_10 : scan19 4825990261 10 = true := by decide +kernel
private theorem ok_4825990261_13 : scan19 4825990261 13 = true := by decide +kernel
private theorem ok_4825990261_17 : scan19 4825990261 17 = true := by decide +kernel
private theorem ok_4825990261_18 : scan19 4825990261 18 = true := by decide +kernel
private theorem ok_4825990261 : scan restMasks prefixMod 4825990261 = true := by
  apply scan_of_t19 4825990261
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4825990261_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4825990261_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4825990261_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4825990261_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4825990261_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4825990261_17
  · exact ok_4825990261_18
private theorem ok_4829053321_0 : scan19 4829053321 0 = true := by decide +kernel
private theorem ok_4829053321_5 : scan19 4829053321 5 = true := by decide +kernel
private theorem ok_4829053321_7 : scan19 4829053321 7 = true := by decide +kernel
private theorem ok_4829053321_10 : scan19 4829053321 10 = true := by decide +kernel
private theorem ok_4829053321_14 : scan19 4829053321 14 = true := by decide +kernel
private theorem ok_4829053321_15 : scan19 4829053321 15 = true := by decide +kernel
private theorem ok_4829053321_16 : scan19 4829053321 16 = true := by decide +kernel
private theorem ok_4829053321 : scan restMasks prefixMod 4829053321 = true := by
  apply scan_of_t19 4829053321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_4829053321_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4829053321_5
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4829053321_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4829053321_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_4829053321_14
  · exact ok_4829053321_15
  · exact ok_4829053321_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]

def shardList11 : List ℕ := [4463992261,4470396841,4481813701,4482370621,4494622861,4507988941,4550593321,4552821001,4558668661,4603500721,4609905301,4623271381,4667546521,4673951101,4693721761,4694557141,4744401481,4757767561,4771412101,4781158201,4783385881,4814851861,4825990261,4829053321]
theorem shard11_ok : shardList11.all (scan restMasks prefixMod) = true := by
  simp only [shardList11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_4463992261, ok_4470396841, ok_4481813701, ok_4482370621, ok_4494622861, ok_4507988941, ok_4550593321, ok_4552821001, ok_4558668661, ok_4603500721, ok_4609905301, ok_4623271381, ok_4667546521, ok_4673951101, ok_4693721761, ok_4694557141, ok_4744401481, ok_4757767561, ok_4771412101, ok_4781158201, ok_4783385881, ok_4814851861, ok_4825990261, ok_4829053321⟩

end SierpinskiBitmapRange19
