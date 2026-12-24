import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard16 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_6403744621_0 : scan19 6403744621 0 = true := by decide +kernel
private theorem ok_6403744621_2 : scan19 6403744621 2 = true := by decide +kernel
private theorem ok_6403744621_5 : scan19 6403744621 5 = true := by decide +kernel
private theorem ok_6403744621_9 : scan19 6403744621 9 = true := by decide +kernel
private theorem ok_6403744621_10 : scan19 6403744621 10 = true := by decide +kernel
private theorem ok_6403744621_11 : scan19 6403744621 11 = true := by decide +kernel
private theorem ok_6403744621_14 : scan19 6403744621 14 = true := by decide +kernel
private theorem ok_6403744621 : scan restMasks prefixMod 6403744621 = true := by
  apply scan_of_t19 6403744621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6403744621_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6403744621_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6403744621_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6403744621_9
  · exact ok_6403744621_10
  · exact ok_6403744621_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6403744621_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6410149201_1 : scan19 6410149201 1 = true := by decide +kernel
private theorem ok_6410149201_2 : scan19 6410149201 2 = true := by decide +kernel
private theorem ok_6410149201_3 : scan19 6410149201 3 = true := by decide +kernel
private theorem ok_6410149201_6 : scan19 6410149201 6 = true := by decide +kernel
private theorem ok_6410149201_11 : scan19 6410149201 11 = true := by decide +kernel
private theorem ok_6410149201_13 : scan19 6410149201 13 = true := by decide +kernel
private theorem ok_6410149201_16 : scan19 6410149201 16 = true := by decide +kernel
private theorem ok_6410149201 : scan restMasks prefixMod 6410149201 = true := by
  apply scan_of_t19 6410149201
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6410149201_1
  · exact ok_6410149201_2
  · exact ok_6410149201_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6410149201_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6410149201_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6410149201_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6410149201_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6467233501_0 : scan19 6467233501 0 = true := by decide +kernel
private theorem ok_6467233501_2 : scan19 6467233501 2 = true := by decide +kernel
private theorem ok_6467233501_5 : scan19 6467233501 5 = true := by decide +kernel
private theorem ok_6467233501_9 : scan19 6467233501 9 = true := by decide +kernel
private theorem ok_6467233501_10 : scan19 6467233501 10 = true := by decide +kernel
private theorem ok_6467233501_11 : scan19 6467233501 11 = true := by decide +kernel
private theorem ok_6467233501_14 : scan19 6467233501 14 = true := by decide +kernel
private theorem ok_6467233501 : scan restMasks prefixMod 6467233501 = true := by
  apply scan_of_t19 6467233501
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6467233501_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6467233501_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6467233501_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6467233501_9
  · exact ok_6467233501_10
  · exact ok_6467233501_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6467233501_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6478371901_1 : scan19 6478371901 1 = true := by decide +kernel
private theorem ok_6478371901_5 : scan19 6478371901 5 = true := by decide +kernel
private theorem ok_6478371901_6 : scan19 6478371901 6 = true := by decide +kernel
private theorem ok_6478371901_7 : scan19 6478371901 7 = true := by decide +kernel
private theorem ok_6478371901_10 : scan19 6478371901 10 = true := by decide +kernel
private theorem ok_6478371901_15 : scan19 6478371901 15 = true := by decide +kernel
private theorem ok_6478371901_17 : scan19 6478371901 17 = true := by decide +kernel
private theorem ok_6478371901 : scan restMasks prefixMod 6478371901 = true := by
  apply scan_of_t19 6478371901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6478371901_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6478371901_5
  · exact ok_6478371901_6
  · exact ok_6478371901_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6478371901_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6478371901_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6478371901_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6480599581_1 : scan19 6480599581 1 = true := by decide +kernel
private theorem ok_6480599581_4 : scan19 6480599581 4 = true := by decide +kernel
private theorem ok_6480599581_8 : scan19 6480599581 8 = true := by decide +kernel
private theorem ok_6480599581_9 : scan19 6480599581 9 = true := by decide +kernel
private theorem ok_6480599581_10 : scan19 6480599581 10 = true := by decide +kernel
private theorem ok_6480599581_13 : scan19 6480599581 13 = true := by decide +kernel
private theorem ok_6480599581_18 : scan19 6480599581 18 = true := by decide +kernel
private theorem ok_6480599581 : scan restMasks prefixMod 6480599581 = true := by
  apply scan_of_t19 6480599581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6480599581_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6480599581_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6480599581_8
  · exact ok_6480599581_9
  · exact ok_6480599581_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6480599581_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6480599581_18
private theorem ok_6481434961_2 : scan19 6481434961 2 = true := by decide +kernel
private theorem ok_6481434961_3 : scan19 6481434961 3 = true := by decide +kernel
private theorem ok_6481434961_4 : scan19 6481434961 4 = true := by decide +kernel
private theorem ok_6481434961_7 : scan19 6481434961 7 = true := by decide +kernel
private theorem ok_6481434961_12 : scan19 6481434961 12 = true := by decide +kernel
private theorem ok_6481434961_14 : scan19 6481434961 14 = true := by decide +kernel
private theorem ok_6481434961_17 : scan19 6481434961 17 = true := by decide +kernel
private theorem ok_6481434961 : scan restMasks prefixMod 6481434961 = true := by
  apply scan_of_t19 6481434961
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6481434961_2
  · exact ok_6481434961_3
  · exact ok_6481434961_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6481434961_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6481434961_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6481434961_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6481434961_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6486447241_0 : scan19 6486447241 0 = true := by decide +kernel
private theorem ok_6486447241_4 : scan19 6486447241 4 = true := by decide +kernel
private theorem ok_6486447241_5 : scan19 6486447241 5 = true := by decide +kernel
private theorem ok_6486447241_6 : scan19 6486447241 6 = true := by decide +kernel
private theorem ok_6486447241_9 : scan19 6486447241 9 = true := by decide +kernel
private theorem ok_6486447241_14 : scan19 6486447241 14 = true := by decide +kernel
private theorem ok_6486447241_16 : scan19 6486447241 16 = true := by decide +kernel
private theorem ok_6486447241 : scan restMasks prefixMod 6486447241 = true := by
  apply scan_of_t19 6486447241
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6486447241_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6486447241_4
  · exact ok_6486447241_5
  · exact ok_6486447241_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6486447241_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6486447241_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6486447241_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6526267021_3 : scan19 6526267021 3 = true := by decide +kernel
private theorem ok_6526267021_4 : scan19 6526267021 4 = true := by decide +kernel
private theorem ok_6526267021_5 : scan19 6526267021 5 = true := by decide +kernel
private theorem ok_6526267021_8 : scan19 6526267021 8 = true := by decide +kernel
private theorem ok_6526267021_13 : scan19 6526267021 13 = true := by decide +kernel
private theorem ok_6526267021_15 : scan19 6526267021 15 = true := by decide +kernel
private theorem ok_6526267021_18 : scan19 6526267021 18 = true := by decide +kernel
private theorem ok_6526267021 : scan restMasks prefixMod 6526267021 = true := by
  apply scan_of_t19 6526267021
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6526267021_3
  · exact ok_6526267021_4
  · exact ok_6526267021_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6526267021_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6526267021_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6526267021_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6526267021_18
private theorem ok_6531279301_1 : scan19 6531279301 1 = true := by decide +kernel
private theorem ok_6531279301_5 : scan19 6531279301 5 = true := by decide +kernel
private theorem ok_6531279301_6 : scan19 6531279301 6 = true := by decide +kernel
private theorem ok_6531279301_7 : scan19 6531279301 7 = true := by decide +kernel
private theorem ok_6531279301_10 : scan19 6531279301 10 = true := by decide +kernel
private theorem ok_6531279301_15 : scan19 6531279301 15 = true := by decide +kernel
private theorem ok_6531279301_17 : scan19 6531279301 17 = true := by decide +kernel
private theorem ok_6531279301 : scan restMasks prefixMod 6531279301 = true := by
  apply scan_of_t19 6531279301
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6531279301_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6531279301_5
  · exact ok_6531279301_6
  · exact ok_6531279301_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6531279301_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6531279301_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6531279301_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6537683881_2 : scan19 6537683881 2 = true := by decide +kernel
private theorem ok_6537683881_7 : scan19 6537683881 7 = true := by decide +kernel
private theorem ok_6537683881_9 : scan19 6537683881 9 = true := by decide +kernel
private theorem ok_6537683881_12 : scan19 6537683881 12 = true := by decide +kernel
private theorem ok_6537683881_16 : scan19 6537683881 16 = true := by decide +kernel
private theorem ok_6537683881_17 : scan19 6537683881 17 = true := by decide +kernel
private theorem ok_6537683881_18 : scan19 6537683881 18 = true := by decide +kernel
private theorem ok_6537683881 : scan restMasks prefixMod 6537683881 = true := by
  apply scan_of_t19 6537683881
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6537683881_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6537683881_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6537683881_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6537683881_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6537683881_16
  · exact ok_6537683881_17
  · exact ok_6537683881_18
private theorem ok_6550493041_0 : scan19 6550493041 0 = true := by decide +kernel
private theorem ok_6550493041_1 : scan19 6550493041 1 = true := by decide +kernel
private theorem ok_6550493041_2 : scan19 6550493041 2 = true := by decide +kernel
private theorem ok_6550493041_5 : scan19 6550493041 5 = true := by decide +kernel
private theorem ok_6550493041_10 : scan19 6550493041 10 = true := by decide +kernel
private theorem ok_6550493041_12 : scan19 6550493041 12 = true := by decide +kernel
private theorem ok_6550493041_15 : scan19 6550493041 15 = true := by decide +kernel
private theorem ok_6550493041 : scan restMasks prefixMod 6550493041 = true := by
  apply scan_of_t19 6550493041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6550493041_0
  · exact ok_6550493041_1
  · exact ok_6550493041_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6550493041_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6550493041_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6550493041_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6550493041_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6551049961_1 : scan19 6551049961 1 = true := by decide +kernel
private theorem ok_6551049961_6 : scan19 6551049961 6 = true := by decide +kernel
private theorem ok_6551049961_8 : scan19 6551049961 8 = true := by decide +kernel
private theorem ok_6551049961_11 : scan19 6551049961 11 = true := by decide +kernel
private theorem ok_6551049961_15 : scan19 6551049961 15 = true := by decide +kernel
private theorem ok_6551049961_16 : scan19 6551049961 16 = true := by decide +kernel
private theorem ok_6551049961_17 : scan19 6551049961 17 = true := by decide +kernel
private theorem ok_6551049961 : scan restMasks prefixMod 6551049961 = true := by
  apply scan_of_t19 6551049961
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6551049961_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6551049961_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6551049961_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6551049961_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6551049961_15
  · exact ok_6551049961_16
  · exact ok_6551049961_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6570263701_1 : scan19 6570263701 1 = true := by decide +kernel
private theorem ok_6570263701_3 : scan19 6570263701 3 = true := by decide +kernel
private theorem ok_6570263701_6 : scan19 6570263701 6 = true := by decide +kernel
private theorem ok_6570263701_10 : scan19 6570263701 10 = true := by decide +kernel
private theorem ok_6570263701_11 : scan19 6570263701 11 = true := by decide +kernel
private theorem ok_6570263701_12 : scan19 6570263701 12 = true := by decide +kernel
private theorem ok_6570263701_15 : scan19 6570263701 15 = true := by decide +kernel
private theorem ok_6570263701 : scan restMasks prefixMod 6570263701 = true := by
  apply scan_of_t19 6570263701
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6570263701_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6570263701_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6570263701_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6570263701_10
  · exact ok_6570263701_11
  · exact ok_6570263701_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6570263701_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6601729681_3 : scan19 6601729681 3 = true := by decide +kernel
private theorem ok_6601729681_5 : scan19 6601729681 5 = true := by decide +kernel
private theorem ok_6601729681_8 : scan19 6601729681 8 = true := by decide +kernel
private theorem ok_6601729681_12 : scan19 6601729681 12 = true := by decide +kernel
private theorem ok_6601729681_13 : scan19 6601729681 13 = true := by decide +kernel
private theorem ok_6601729681_14 : scan19 6601729681 14 = true := by decide +kernel
private theorem ok_6601729681_17 : scan19 6601729681 17 = true := by decide +kernel
private theorem ok_6601729681 : scan restMasks prefixMod 6601729681 = true := by
  apply scan_of_t19 6601729681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6601729681_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6601729681_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6601729681_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6601729681_12
  · exact ok_6601729681_13
  · exact ok_6601729681_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6601729681_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6615095761_2 : scan19 6615095761 2 = true := by decide +kernel
private theorem ok_6615095761_4 : scan19 6615095761 4 = true := by decide +kernel
private theorem ok_6615095761_7 : scan19 6615095761 7 = true := by decide +kernel
private theorem ok_6615095761_11 : scan19 6615095761 11 = true := by decide +kernel
private theorem ok_6615095761_12 : scan19 6615095761 12 = true := by decide +kernel
private theorem ok_6615095761_13 : scan19 6615095761 13 = true := by decide +kernel
private theorem ok_6615095761_16 : scan19 6615095761 16 = true := by decide +kernel
private theorem ok_6615095761 : scan restMasks prefixMod 6615095761 = true := by
  apply scan_of_t19 6615095761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6615095761_2
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6615095761_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6615095761_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6615095761_11
  · exact ok_6615095761_12
  · exact ok_6615095761_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6615095761_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6622335721_2 : scan19 6622335721 2 = true := by decide +kernel
private theorem ok_6622335721_7 : scan19 6622335721 7 = true := by decide +kernel
private theorem ok_6622335721_9 : scan19 6622335721 9 = true := by decide +kernel
private theorem ok_6622335721_12 : scan19 6622335721 12 = true := by decide +kernel
private theorem ok_6622335721_16 : scan19 6622335721 16 = true := by decide +kernel
private theorem ok_6622335721_17 : scan19 6622335721 17 = true := by decide +kernel
private theorem ok_6622335721_18 : scan19 6622335721 18 = true := by decide +kernel
private theorem ok_6622335721 : scan restMasks prefixMod 6622335721 = true := by
  apply scan_of_t19 6622335721
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6622335721_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6622335721_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6622335721_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6622335721_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6622335721_16
  · exact ok_6622335721_17
  · exact ok_6622335721_18
private theorem ok_6667167781_0 : scan19 6667167781 0 = true := by decide +kernel
private theorem ok_6667167781_3 : scan19 6667167781 3 = true := by decide +kernel
private theorem ok_6667167781_8 : scan19 6667167781 8 = true := by decide +kernel
private theorem ok_6667167781_10 : scan19 6667167781 10 = true := by decide +kernel
private theorem ok_6667167781_13 : scan19 6667167781 13 = true := by decide +kernel
private theorem ok_6667167781_17 : scan19 6667167781 17 = true := by decide +kernel
private theorem ok_6667167781_18 : scan19 6667167781 18 = true := by decide +kernel
private theorem ok_6667167781 : scan restMasks prefixMod 6667167781 = true := by
  apply scan_of_t19 6667167781
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6667167781_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6667167781_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6667167781_8
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6667167781_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6667167781_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6667167781_17
  · exact ok_6667167781_18
private theorem ok_6672180061_0 : scan19 6672180061 0 = true := by decide +kernel
private theorem ok_6672180061_1 : scan19 6672180061 1 = true := by decide +kernel
private theorem ok_6672180061_2 : scan19 6672180061 2 = true := by decide +kernel
private theorem ok_6672180061_5 : scan19 6672180061 5 = true := by decide +kernel
private theorem ok_6672180061_10 : scan19 6672180061 10 = true := by decide +kernel
private theorem ok_6672180061_12 : scan19 6672180061 12 = true := by decide +kernel
private theorem ok_6672180061_15 : scan19 6672180061 15 = true := by decide +kernel
private theorem ok_6672180061 : scan restMasks prefixMod 6672180061 = true := by
  apply scan_of_t19 6672180061
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6672180061_0
  · exact ok_6672180061_1
  · exact ok_6672180061_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6672180061_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6672180061_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6672180061_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6672180061_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6699190681_1 : scan19 6699190681 1 = true := by decide +kernel
private theorem ok_6699190681_6 : scan19 6699190681 6 = true := by decide +kernel
private theorem ok_6699190681_8 : scan19 6699190681 8 = true := by decide +kernel
private theorem ok_6699190681_11 : scan19 6699190681 11 = true := by decide +kernel
private theorem ok_6699190681_15 : scan19 6699190681 15 = true := by decide +kernel
private theorem ok_6699190681_16 : scan19 6699190681 16 = true := by decide +kernel
private theorem ok_6699190681_17 : scan19 6699190681 17 = true := by decide +kernel
private theorem ok_6699190681 : scan restMasks prefixMod 6699190681 = true := by
  apply scan_of_t19 6699190681
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6699190681_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6699190681_6
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6699190681_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6699190681_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6699190681_15
  · exact ok_6699190681_16
  · exact ok_6699190681_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6708936781_2 : scan19 6708936781 2 = true := by decide +kernel
private theorem ok_6708936781_3 : scan19 6708936781 3 = true := by decide +kernel
private theorem ok_6708936781_4 : scan19 6708936781 4 = true := by decide +kernel
private theorem ok_6708936781_7 : scan19 6708936781 7 = true := by decide +kernel
private theorem ok_6708936781_12 : scan19 6708936781 12 = true := by decide +kernel
private theorem ok_6708936781_14 : scan19 6708936781 14 = true := by decide +kernel
private theorem ok_6708936781_17 : scan19 6708936781 17 = true := by decide +kernel
private theorem ok_6708936781 : scan restMasks prefixMod 6708936781 = true := by
  apply scan_of_t19 6708936781
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6708936781_2
  · exact ok_6708936781_3
  · exact ok_6708936781_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6708936781_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6708936781_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6708936781_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6708936781_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6711164461_1 : scan19 6711164461 1 = true := by decide +kernel
private theorem ok_6711164461_5 : scan19 6711164461 5 = true := by decide +kernel
private theorem ok_6711164461_6 : scan19 6711164461 6 = true := by decide +kernel
private theorem ok_6711164461_7 : scan19 6711164461 7 = true := by decide +kernel
private theorem ok_6711164461_10 : scan19 6711164461 10 = true := by decide +kernel
private theorem ok_6711164461_15 : scan19 6711164461 15 = true := by decide +kernel
private theorem ok_6711164461_17 : scan19 6711164461 17 = true := by decide +kernel
private theorem ok_6711164461 : scan restMasks prefixMod 6711164461 = true := by
  apply scan_of_t19 6711164461
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6711164461_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6711164461_5
  · exact ok_6711164461_6
  · exact ok_6711164461_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6711164461_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6711164461_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6711164461_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6753768841_3 : scan19 6753768841 3 = true := by decide +kernel
private theorem ok_6753768841_4 : scan19 6753768841 4 = true := by decide +kernel
private theorem ok_6753768841_5 : scan19 6753768841 5 = true := by decide +kernel
private theorem ok_6753768841_8 : scan19 6753768841 8 = true := by decide +kernel
private theorem ok_6753768841_13 : scan19 6753768841 13 = true := by decide +kernel
private theorem ok_6753768841_15 : scan19 6753768841 15 = true := by decide +kernel
private theorem ok_6753768841_18 : scan19 6753768841 18 = true := by decide +kernel
private theorem ok_6753768841 : scan restMasks prefixMod 6753768841 = true := by
  apply scan_of_t19 6753768841
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6753768841_3
  · exact ok_6753768841_4
  · exact ok_6753768841_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6753768841_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6753768841_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6753768841_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6753768841_18
private theorem ok_6755996521_2 : scan19 6755996521 2 = true := by decide +kernel
private theorem ok_6755996521_6 : scan19 6755996521 6 = true := by decide +kernel
private theorem ok_6755996521_7 : scan19 6755996521 7 = true := by decide +kernel
private theorem ok_6755996521_8 : scan19 6755996521 8 = true := by decide +kernel
private theorem ok_6755996521_11 : scan19 6755996521 11 = true := by decide +kernel
private theorem ok_6755996521_16 : scan19 6755996521 16 = true := by decide +kernel
private theorem ok_6755996521_18 : scan19 6755996521 18 = true := by decide +kernel
private theorem ok_6755996521 : scan restMasks prefixMod 6755996521 = true := by
  apply scan_of_t19 6755996521
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6755996521_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6755996521_6
  · exact ok_6755996521_7
  · exact ok_6755996521_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6755996521_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6755996521_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6755996521_18
private theorem ok_6761844181_2 : scan19 6761844181 2 = true := by decide +kernel
private theorem ok_6761844181_3 : scan19 6761844181 3 = true := by decide +kernel
private theorem ok_6761844181_4 : scan19 6761844181 4 = true := by decide +kernel
private theorem ok_6761844181_7 : scan19 6761844181 7 = true := by decide +kernel
private theorem ok_6761844181_12 : scan19 6761844181 12 = true := by decide +kernel
private theorem ok_6761844181_14 : scan19 6761844181 14 = true := by decide +kernel
private theorem ok_6761844181_17 : scan19 6761844181 17 = true := by decide +kernel
private theorem ok_6761844181 : scan restMasks prefixMod 6761844181 = true := by
  apply scan_of_t19 6761844181
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6761844181_2
  · exact ok_6761844181_3
  · exact ok_6761844181_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6761844181_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6761844181_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6761844181_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6761844181_17
  · simp [scan19, fastBit, prefixMod]

def shardList16 : List ℕ := [6403744621,6410149201,6467233501,6478371901,6480599581,6481434961,6486447241,6526267021,6531279301,6537683881,6550493041,6551049961,6570263701,6601729681,6615095761,6622335721,6667167781,6672180061,6699190681,6708936781,6711164461,6753768841,6755996521,6761844181]
theorem shard16_ok : shardList16.all (scan restMasks prefixMod) = true := by
  simp only [shardList16, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_6403744621, ok_6410149201, ok_6467233501, ok_6478371901, ok_6480599581, ok_6481434961, ok_6486447241, ok_6526267021, ok_6531279301, ok_6537683881, ok_6550493041, ok_6551049961, ok_6570263701, ok_6601729681, ok_6615095761, ok_6622335721, ok_6667167781, ok_6672180061, ok_6699190681, ok_6708936781, ok_6711164461, ok_6753768841, ok_6755996521, ok_6761844181⟩

end SierpinskiBitmapRange19
