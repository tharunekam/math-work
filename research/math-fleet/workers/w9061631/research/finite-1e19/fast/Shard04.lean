import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard04 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_1511480881_2 : scan19 1511480881 2 = true := by decide +kernel
private theorem ok_1511480881_7 : scan19 1511480881 7 = true := by decide +kernel
private theorem ok_1511480881_9 : scan19 1511480881 9 = true := by decide +kernel
private theorem ok_1511480881_12 : scan19 1511480881 12 = true := by decide +kernel
private theorem ok_1511480881_16 : scan19 1511480881 16 = true := by decide +kernel
private theorem ok_1511480881_17 : scan19 1511480881 17 = true := by decide +kernel
private theorem ok_1511480881_18 : scan19 1511480881 18 = true := by decide +kernel
private theorem ok_1511480881 : scan restMasks prefixMod 1511480881 = true := by
  apply scan_of_t19 1511480881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1511480881_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1511480881_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1511480881_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1511480881_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1511480881_16
  · exact ok_1511480881_17
  · exact ok_1511480881_18
private theorem ok_1536263821_0 : scan19 1536263821 0 = true := by decide +kernel
private theorem ok_1536263821_2 : scan19 1536263821 2 = true := by decide +kernel
private theorem ok_1536263821_5 : scan19 1536263821 5 = true := by decide +kernel
private theorem ok_1536263821_9 : scan19 1536263821 9 = true := by decide +kernel
private theorem ok_1536263821_10 : scan19 1536263821 10 = true := by decide +kernel
private theorem ok_1536263821_11 : scan19 1536263821 11 = true := by decide +kernel
private theorem ok_1536263821_14 : scan19 1536263821 14 = true := by decide +kernel
private theorem ok_1536263821 : scan restMasks prefixMod 1536263821 = true := by
  apply scan_of_t19 1536263821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1536263821_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1536263821_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1536263821_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1536263821_9
  · exact ok_1536263821_10
  · exact ok_1536263821_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1536263821_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1537099201_3 : scan19 1537099201 3 = true := by decide +kernel
private theorem ok_1537099201_4 : scan19 1537099201 4 = true := by decide +kernel
private theorem ok_1537099201_5 : scan19 1537099201 5 = true := by decide +kernel
private theorem ok_1537099201_8 : scan19 1537099201 8 = true := by decide +kernel
private theorem ok_1537099201_13 : scan19 1537099201 13 = true := by decide +kernel
private theorem ok_1537099201_15 : scan19 1537099201 15 = true := by decide +kernel
private theorem ok_1537099201_18 : scan19 1537099201 18 = true := by decide +kernel
private theorem ok_1537099201 : scan restMasks prefixMod 1537099201 = true := by
  apply scan_of_t19 1537099201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1537099201_3
  · exact ok_1537099201_4
  · exact ok_1537099201_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1537099201_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1537099201_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1537099201_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1537099201_18
private theorem ok_1553249881_1 : scan19 1553249881 1 = true := by decide +kernel
private theorem ok_1553249881_2 : scan19 1553249881 2 = true := by decide +kernel
private theorem ok_1553249881_3 : scan19 1553249881 3 = true := by decide +kernel
private theorem ok_1553249881_6 : scan19 1553249881 6 = true := by decide +kernel
private theorem ok_1553249881_11 : scan19 1553249881 11 = true := by decide +kernel
private theorem ok_1553249881_13 : scan19 1553249881 13 = true := by decide +kernel
private theorem ok_1553249881_16 : scan19 1553249881 16 = true := by decide +kernel
private theorem ok_1553249881 : scan restMasks prefixMod 1553249881 = true := by
  apply scan_of_t19 1553249881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1553249881_1
  · exact ok_1553249881_2
  · exact ok_1553249881_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1553249881_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1553249881_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1553249881_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1553249881_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1581095881_1 : scan19 1581095881 1 = true := by decide +kernel
private theorem ok_1581095881_3 : scan19 1581095881 3 = true := by decide +kernel
private theorem ok_1581095881_6 : scan19 1581095881 6 = true := by decide +kernel
private theorem ok_1581095881_10 : scan19 1581095881 10 = true := by decide +kernel
private theorem ok_1581095881_11 : scan19 1581095881 11 = true := by decide +kernel
private theorem ok_1581095881_12 : scan19 1581095881 12 = true := by decide +kernel
private theorem ok_1581095881_15 : scan19 1581095881 15 = true := by decide +kernel
private theorem ok_1581095881 : scan restMasks prefixMod 1581095881 = true := by
  apply scan_of_t19 1581095881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1581095881_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1581095881_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1581095881_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1581095881_10
  · exact ok_1581095881_11
  · exact ok_1581095881_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1581095881_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1638180181_0 : scan19 1638180181 0 = true := by decide +kernel
private theorem ok_1638180181_1 : scan19 1638180181 1 = true := by decide +kernel
private theorem ok_1638180181_4 : scan19 1638180181 4 = true := by decide +kernel
private theorem ok_1638180181_9 : scan19 1638180181 9 = true := by decide +kernel
private theorem ok_1638180181_11 : scan19 1638180181 11 = true := by decide +kernel
private theorem ok_1638180181_14 : scan19 1638180181 14 = true := by decide +kernel
private theorem ok_1638180181_18 : scan19 1638180181 18 = true := by decide +kernel
private theorem ok_1638180181 : scan restMasks prefixMod 1638180181 = true := by
  apply scan_of_t19 1638180181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1638180181_0
  · exact ok_1638180181_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1638180181_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1638180181_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1638180181_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1638180181_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1638180181_18
private theorem ok_1652381641_2 : scan19 1652381641 2 = true := by decide +kernel
private theorem ok_1652381641_4 : scan19 1652381641 4 = true := by decide +kernel
private theorem ok_1652381641_7 : scan19 1652381641 7 = true := by decide +kernel
private theorem ok_1652381641_11 : scan19 1652381641 11 = true := by decide +kernel
private theorem ok_1652381641_12 : scan19 1652381641 12 = true := by decide +kernel
private theorem ok_1652381641_13 : scan19 1652381641 13 = true := by decide +kernel
private theorem ok_1652381641_16 : scan19 1652381641 16 = true := by decide +kernel
private theorem ok_1652381641 : scan restMasks prefixMod 1652381641 = true := by
  apply scan_of_t19 1652381641
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1652381641_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1652381641_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1652381641_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1652381641_11
  · exact ok_1652381641_12
  · exact ok_1652381641_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1652381641_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1668532321_0 : scan19 1668532321 0 = true := by decide +kernel
private theorem ok_1668532321_2 : scan19 1668532321 2 = true := by decide +kernel
private theorem ok_1668532321_5 : scan19 1668532321 5 = true := by decide +kernel
private theorem ok_1668532321_9 : scan19 1668532321 9 = true := by decide +kernel
private theorem ok_1668532321_10 : scan19 1668532321 10 = true := by decide +kernel
private theorem ok_1668532321_11 : scan19 1668532321 11 = true := by decide +kernel
private theorem ok_1668532321_14 : scan19 1668532321 14 = true := by decide +kernel
private theorem ok_1668532321 : scan restMasks prefixMod 1668532321 = true := by
  apply scan_of_t19 1668532321
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1668532321_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1668532321_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1668532321_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1668532321_9
  · exact ok_1668532321_10
  · exact ok_1668532321_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1668532321_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1694150641_1 : scan19 1694150641 1 = true := by decide +kernel
private theorem ok_1694150641_6 : scan19 1694150641 6 = true := by decide +kernel
private theorem ok_1694150641_8 : scan19 1694150641 8 = true := by decide +kernel
private theorem ok_1694150641_11 : scan19 1694150641 11 = true := by decide +kernel
private theorem ok_1694150641_15 : scan19 1694150641 15 = true := by decide +kernel
private theorem ok_1694150641_16 : scan19 1694150641 16 = true := by decide +kernel
private theorem ok_1694150641_17 : scan19 1694150641 17 = true := by decide +kernel
private theorem ok_1694150641 : scan restMasks prefixMod 1694150641 = true := by
  apply scan_of_t19 1694150641
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1694150641_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1694150641_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1694150641_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1694150641_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1694150641_15
  · exact ok_1694150641_16
  · exact ok_1694150641_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1721996641_1 : scan19 1721996641 1 = true := by decide +kernel
private theorem ok_1721996641_5 : scan19 1721996641 5 = true := by decide +kernel
private theorem ok_1721996641_6 : scan19 1721996641 6 = true := by decide +kernel
private theorem ok_1721996641_7 : scan19 1721996641 7 = true := by decide +kernel
private theorem ok_1721996641_10 : scan19 1721996641 10 = true := by decide +kernel
private theorem ok_1721996641_15 : scan19 1721996641 15 = true := by decide +kernel
private theorem ok_1721996641_17 : scan19 1721996641 17 = true := by decide +kernel
private theorem ok_1721996641 : scan restMasks prefixMod 1721996641 = true := by
  apply scan_of_t19 1721996641
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1721996641_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1721996641_5
  · exact ok_1721996641_6
  · exact ok_1721996641_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1721996641_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1721996641_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1721996641_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1738982701_2 : scan19 1738982701 2 = true := by decide +kernel
private theorem ok_1738982701_7 : scan19 1738982701 7 = true := by decide +kernel
private theorem ok_1738982701_9 : scan19 1738982701 9 = true := by decide +kernel
private theorem ok_1738982701_12 : scan19 1738982701 12 = true := by decide +kernel
private theorem ok_1738982701_16 : scan19 1738982701 16 = true := by decide +kernel
private theorem ok_1738982701_17 : scan19 1738982701 17 = true := by decide +kernel
private theorem ok_1738982701_18 : scan19 1738982701 18 = true := by decide +kernel
private theorem ok_1738982701 : scan restMasks prefixMod 1738982701 = true := by
  apply scan_of_t19 1738982701
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1738982701_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1738982701_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1738982701_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1738982701_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1738982701_16
  · exact ok_1738982701_17
  · exact ok_1738982701_18
private theorem ok_1764601021_3 : scan19 1764601021 3 = true := by decide +kernel
private theorem ok_1764601021_4 : scan19 1764601021 4 = true := by decide +kernel
private theorem ok_1764601021_5 : scan19 1764601021 5 = true := by decide +kernel
private theorem ok_1764601021_8 : scan19 1764601021 8 = true := by decide +kernel
private theorem ok_1764601021_13 : scan19 1764601021 13 = true := by decide +kernel
private theorem ok_1764601021_15 : scan19 1764601021 15 = true := by decide +kernel
private theorem ok_1764601021_18 : scan19 1764601021 18 = true := by decide +kernel
private theorem ok_1764601021 : scan restMasks prefixMod 1764601021 = true := by
  apply scan_of_t19 1764601021
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1764601021_3
  · exact ok_1764601021_4
  · exact ok_1764601021_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1764601021_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1764601021_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1764601021_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1764601021_18
private theorem ok_1772676361_2 : scan19 1772676361 2 = true := by decide +kernel
private theorem ok_1772676361_3 : scan19 1772676361 3 = true := by decide +kernel
private theorem ok_1772676361_4 : scan19 1772676361 4 = true := by decide +kernel
private theorem ok_1772676361_7 : scan19 1772676361 7 = true := by decide +kernel
private theorem ok_1772676361_12 : scan19 1772676361 12 = true := by decide +kernel
private theorem ok_1772676361_14 : scan19 1772676361 14 = true := by decide +kernel
private theorem ok_1772676361_17 : scan19 1772676361 17 = true := by decide +kernel
private theorem ok_1772676361 : scan restMasks prefixMod 1772676361 = true := by
  apply scan_of_t19 1772676361
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1772676361_2
  · exact ok_1772676361_3
  · exact ok_1772676361_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1772676361_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1772676361_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1772676361_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1772676361_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1799686981_0 : scan19 1799686981 0 = true := by decide +kernel
private theorem ok_1799686981_3 : scan19 1799686981 3 = true := by decide +kernel
private theorem ok_1799686981_8 : scan19 1799686981 8 = true := by decide +kernel
private theorem ok_1799686981_10 : scan19 1799686981 10 = true := by decide +kernel
private theorem ok_1799686981_13 : scan19 1799686981 13 = true := by decide +kernel
private theorem ok_1799686981_17 : scan19 1799686981 17 = true := by decide +kernel
private theorem ok_1799686981_18 : scan19 1799686981 18 = true := by decide +kernel
private theorem ok_1799686981 : scan restMasks prefixMod 1799686981 = true := by
  apply scan_of_t19 1799686981
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1799686981_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1799686981_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1799686981_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1799686981_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1799686981_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1799686981_17
  · exact ok_1799686981_18
private theorem ok_1809433081_0 : scan19 1809433081 0 = true := by decide +kernel
private theorem ok_1809433081_4 : scan19 1809433081 4 = true := by decide +kernel
private theorem ok_1809433081_5 : scan19 1809433081 5 = true := by decide +kernel
private theorem ok_1809433081_6 : scan19 1809433081 6 = true := by decide +kernel
private theorem ok_1809433081_9 : scan19 1809433081 9 = true := by decide +kernel
private theorem ok_1809433081_14 : scan19 1809433081 14 = true := by decide +kernel
private theorem ok_1809433081_16 : scan19 1809433081 16 = true := by decide +kernel
private theorem ok_1809433081 : scan restMasks prefixMod 1809433081 = true := by
  apply scan_of_t19 1809433081
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1809433081_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1809433081_4
  · exact ok_1809433081_5
  · exact ok_1809433081_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1809433081_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1809433081_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1809433081_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1811660761_0 : scan19 1811660761 0 = true := by decide +kernel
private theorem ok_1811660761_3 : scan19 1811660761 3 = true := by decide +kernel
private theorem ok_1811660761_7 : scan19 1811660761 7 = true := by decide +kernel
private theorem ok_1811660761_8 : scan19 1811660761 8 = true := by decide +kernel
private theorem ok_1811660761_9 : scan19 1811660761 9 = true := by decide +kernel
private theorem ok_1811660761_12 : scan19 1811660761 12 = true := by decide +kernel
private theorem ok_1811660761_17 : scan19 1811660761 17 = true := by decide +kernel
private theorem ok_1811660761 : scan restMasks prefixMod 1811660761 = true := by
  apply scan_of_t19 1811660761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1811660761_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1811660761_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1811660761_7
  · exact ok_1811660761_8
  · exact ok_1811660761_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1811660761_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1811660761_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1857328201_2 : scan19 1857328201 2 = true := by decide +kernel
private theorem ok_1857328201_3 : scan19 1857328201 3 = true := by decide +kernel
private theorem ok_1857328201_4 : scan19 1857328201 4 = true := by decide +kernel
private theorem ok_1857328201_7 : scan19 1857328201 7 = true := by decide +kernel
private theorem ok_1857328201_12 : scan19 1857328201 12 = true := by decide +kernel
private theorem ok_1857328201_14 : scan19 1857328201 14 = true := by decide +kernel
private theorem ok_1857328201_17 : scan19 1857328201 17 = true := by decide +kernel
private theorem ok_1857328201 : scan restMasks prefixMod 1857328201 = true := by
  apply scan_of_t19 1857328201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1857328201_2
  · exact ok_1857328201_3
  · exact ok_1857328201_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1857328201_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1857328201_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1857328201_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1857328201_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1873478881_0 : scan19 1873478881 0 = true := by decide +kernel
private theorem ok_1873478881_1 : scan19 1873478881 1 = true := by decide +kernel
private theorem ok_1873478881_2 : scan19 1873478881 2 = true := by decide +kernel
private theorem ok_1873478881_5 : scan19 1873478881 5 = true := by decide +kernel
private theorem ok_1873478881_10 : scan19 1873478881 10 = true := by decide +kernel
private theorem ok_1873478881_12 : scan19 1873478881 12 = true := by decide +kernel
private theorem ok_1873478881_15 : scan19 1873478881 15 = true := by decide +kernel
private theorem ok_1873478881 : scan restMasks prefixMod 1873478881 = true := by
  apply scan_of_t19 1873478881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_1873478881_0
  · exact ok_1873478881_1
  · exact ok_1873478881_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1873478881_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1873478881_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1873478881_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1873478881_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1879883461_2 : scan19 1879883461 2 = true := by decide +kernel
private theorem ok_1879883461_4 : scan19 1879883461 4 = true := by decide +kernel
private theorem ok_1879883461_7 : scan19 1879883461 7 = true := by decide +kernel
private theorem ok_1879883461_11 : scan19 1879883461 11 = true := by decide +kernel
private theorem ok_1879883461_12 : scan19 1879883461 12 = true := by decide +kernel
private theorem ok_1879883461_13 : scan19 1879883461 13 = true := by decide +kernel
private theorem ok_1879883461_16 : scan19 1879883461 16 = true := by decide +kernel
private theorem ok_1879883461 : scan restMasks prefixMod 1879883461 = true := by
  apply scan_of_t19 1879883461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1879883461_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1879883461_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1879883461_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1879883461_11
  · exact ok_1879883461_12
  · exact ok_1879883461_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1879883461_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1888515721_2 : scan19 1888515721 2 = true := by decide +kernel
private theorem ok_1888515721_6 : scan19 1888515721 6 = true := by decide +kernel
private theorem ok_1888515721_7 : scan19 1888515721 7 = true := by decide +kernel
private theorem ok_1888515721_8 : scan19 1888515721 8 = true := by decide +kernel
private theorem ok_1888515721_11 : scan19 1888515721 11 = true := by decide +kernel
private theorem ok_1888515721_16 : scan19 1888515721 16 = true := by decide +kernel
private theorem ok_1888515721_18 : scan19 1888515721 18 = true := by decide +kernel
private theorem ok_1888515721 : scan restMasks prefixMod 1888515721 = true := by
  apply scan_of_t19 1888515721
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1888515721_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1888515721_6
  · exact ok_1888515721_7
  · exact ok_1888515721_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1888515721_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1888515721_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1888515721_18
private theorem ok_1952561521_2 : scan19 1952561521 2 = true := by decide +kernel
private theorem ok_1952561521_3 : scan19 1952561521 3 = true := by decide +kernel
private theorem ok_1952561521_4 : scan19 1952561521 4 = true := by decide +kernel
private theorem ok_1952561521_7 : scan19 1952561521 7 = true := by decide +kernel
private theorem ok_1952561521_12 : scan19 1952561521 12 = true := by decide +kernel
private theorem ok_1952561521_14 : scan19 1952561521 14 = true := by decide +kernel
private theorem ok_1952561521_17 : scan19 1952561521 17 = true := by decide +kernel
private theorem ok_1952561521 : scan restMasks prefixMod 1952561521 = true := by
  apply scan_of_t19 1952561521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1952561521_2
  · exact ok_1952561521_3
  · exact ok_1952561521_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1952561521_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1952561521_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1952561521_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1952561521_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_1985419801_4 : scan19 1985419801 4 = true := by decide +kernel
private theorem ok_1985419801_6 : scan19 1985419801 6 = true := by decide +kernel
private theorem ok_1985419801_9 : scan19 1985419801 9 = true := by decide +kernel
private theorem ok_1985419801_13 : scan19 1985419801 13 = true := by decide +kernel
private theorem ok_1985419801_14 : scan19 1985419801 14 = true := by decide +kernel
private theorem ok_1985419801_15 : scan19 1985419801 15 = true := by decide +kernel
private theorem ok_1985419801_18 : scan19 1985419801 18 = true := by decide +kernel
private theorem ok_1985419801 : scan restMasks prefixMod 1985419801 = true := by
  apply scan_of_t19 1985419801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1985419801_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1985419801_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1985419801_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1985419801_13
  · exact ok_1985419801_14
  · exact ok_1985419801_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1985419801_18
private theorem ok_1997393581_3 : scan19 1997393581 3 = true := by decide +kernel
private theorem ok_1997393581_4 : scan19 1997393581 4 = true := by decide +kernel
private theorem ok_1997393581_5 : scan19 1997393581 5 = true := by decide +kernel
private theorem ok_1997393581_8 : scan19 1997393581 8 = true := by decide +kernel
private theorem ok_1997393581_13 : scan19 1997393581 13 = true := by decide +kernel
private theorem ok_1997393581_15 : scan19 1997393581 15 = true := by decide +kernel
private theorem ok_1997393581_18 : scan19 1997393581 18 = true := by decide +kernel
private theorem ok_1997393581 : scan restMasks prefixMod 1997393581 = true := by
  apply scan_of_t19 1997393581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1997393581_3
  · exact ok_1997393581_4
  · exact ok_1997393581_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1997393581_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1997393581_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1997393581_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_1997393581_18
private theorem ok_2003241241_0 : scan19 2003241241 0 = true := by decide +kernel
private theorem ok_2003241241_1 : scan19 2003241241 1 = true := by decide +kernel
private theorem ok_2003241241_4 : scan19 2003241241 4 = true := by decide +kernel
private theorem ok_2003241241_9 : scan19 2003241241 9 = true := by decide +kernel
private theorem ok_2003241241_11 : scan19 2003241241 11 = true := by decide +kernel
private theorem ok_2003241241_14 : scan19 2003241241 14 = true := by decide +kernel
private theorem ok_2003241241_18 : scan19 2003241241 18 = true := by decide +kernel
private theorem ok_2003241241 : scan restMasks prefixMod 2003241241 = true := by
  apply scan_of_t19 2003241241
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_2003241241_0
  · exact ok_2003241241_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2003241241_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2003241241_9
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2003241241_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2003241241_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_2003241241_18

def shardList04 : List ℕ := [1511480881,1536263821,1537099201,1553249881,1581095881,1638180181,1652381641,1668532321,1694150641,1721996641,1738982701,1764601021,1772676361,1799686981,1809433081,1811660761,1857328201,1873478881,1879883461,1888515721,1952561521,1985419801,1997393581,2003241241]
theorem shard04_ok : shardList04.all (scan restMasks prefixMod) = true := by
  simp only [shardList04, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_1511480881, ok_1536263821, ok_1537099201, ok_1553249881, ok_1581095881, ok_1638180181, ok_1652381641, ok_1668532321, ok_1694150641, ok_1721996641, ok_1738982701, ok_1764601021, ok_1772676361, ok_1799686981, ok_1809433081, ok_1811660761, ok_1857328201, ok_1873478881, ok_1879883461, ok_1888515721, ok_1952561521, ok_1985419801, ok_1997393581, ok_2003241241⟩

end SierpinskiBitmapRange19
