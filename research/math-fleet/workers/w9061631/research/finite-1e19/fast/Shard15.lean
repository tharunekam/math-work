import SierpinskiCompute19Fast.Base

/-! Matrix shard Shard15 covering 24 of the 480 prefix residues for 10^19. -/

namespace SierpinskiBitmapRange19

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem ok_5980485421_0 : scan19 5980485421 0 = true := by decide +kernel
private theorem ok_5980485421_2 : scan19 5980485421 2 = true := by decide +kernel
private theorem ok_5980485421_5 : scan19 5980485421 5 = true := by decide +kernel
private theorem ok_5980485421_9 : scan19 5980485421 9 = true := by decide +kernel
private theorem ok_5980485421_10 : scan19 5980485421 10 = true := by decide +kernel
private theorem ok_5980485421_11 : scan19 5980485421 11 = true := by decide +kernel
private theorem ok_5980485421_14 : scan19 5980485421 14 = true := by decide +kernel
private theorem ok_5980485421 : scan restMasks prefixMod 5980485421 = true := by
  apply scan_of_t19 5980485421
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_5980485421_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5980485421_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5980485421_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5980485421_9
  · exact ok_5980485421_10
  · exact ok_5980485421_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_5980485421_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6010837561_0 : scan19 6010837561 0 = true := by decide +kernel
private theorem ok_6010837561_1 : scan19 6010837561 1 = true := by decide +kernel
private theorem ok_6010837561_2 : scan19 6010837561 2 = true := by decide +kernel
private theorem ok_6010837561_5 : scan19 6010837561 5 = true := by decide +kernel
private theorem ok_6010837561_10 : scan19 6010837561 10 = true := by decide +kernel
private theorem ok_6010837561_12 : scan19 6010837561 12 = true := by decide +kernel
private theorem ok_6010837561_15 : scan19 6010837561 15 = true := by decide +kernel
private theorem ok_6010837561 : scan restMasks prefixMod 6010837561 = true := by
  apply scan_of_t19 6010837561
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6010837561_0
  · exact ok_6010837561_1
  · exact ok_6010837561_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6010837561_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6010837561_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6010837561_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6010837561_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6044531221_1 : scan19 6044531221 1 = true := by decide +kernel
private theorem ok_6044531221_5 : scan19 6044531221 5 = true := by decide +kernel
private theorem ok_6044531221_6 : scan19 6044531221 6 = true := by decide +kernel
private theorem ok_6044531221_7 : scan19 6044531221 7 = true := by decide +kernel
private theorem ok_6044531221_10 : scan19 6044531221 10 = true := by decide +kernel
private theorem ok_6044531221_15 : scan19 6044531221 15 = true := by decide +kernel
private theorem ok_6044531221_17 : scan19 6044531221 17 = true := by decide +kernel
private theorem ok_6044531221 : scan restMasks prefixMod 6044531221 = true := by
  apply scan_of_t19 6044531221
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6044531221_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6044531221_5
  · exact ok_6044531221_6
  · exact ok_6044531221_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6044531221_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6044531221_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6044531221_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6071541841_1 : scan19 6071541841 1 = true := by decide +kernel
private theorem ok_6071541841_2 : scan19 6071541841 2 = true := by decide +kernel
private theorem ok_6071541841_3 : scan19 6071541841 3 = true := by decide +kernel
private theorem ok_6071541841_6 : scan19 6071541841 6 = true := by decide +kernel
private theorem ok_6071541841_11 : scan19 6071541841 11 = true := by decide +kernel
private theorem ok_6071541841_13 : scan19 6071541841 13 = true := by decide +kernel
private theorem ok_6071541841_16 : scan19 6071541841 16 = true := by decide +kernel
private theorem ok_6071541841 : scan restMasks prefixMod 6071541841 = true := by
  apply scan_of_t19 6071541841
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6071541841_1
  · exact ok_6071541841_2
  · exact ok_6071541841_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6071541841_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6071541841_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6071541841_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6071541841_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6083515621_1 : scan19 6083515621 1 = true := by decide +kernel
private theorem ok_6083515621_3 : scan19 6083515621 3 = true := by decide +kernel
private theorem ok_6083515621_6 : scan19 6083515621 6 = true := by decide +kernel
private theorem ok_6083515621_10 : scan19 6083515621 10 = true := by decide +kernel
private theorem ok_6083515621_11 : scan19 6083515621 11 = true := by decide +kernel
private theorem ok_6083515621_12 : scan19 6083515621 12 = true := by decide +kernel
private theorem ok_6083515621_15 : scan19 6083515621 15 = true := by decide +kernel
private theorem ok_6083515621 : scan restMasks prefixMod 6083515621 = true := by
  apply scan_of_t19 6083515621
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6083515621_1
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6083515621_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6083515621_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6083515621_10
  · exact ok_6083515621_11
  · exact ok_6083515621_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6083515621_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6134195341_0 : scan19 6134195341 0 = true := by decide +kernel
private theorem ok_6134195341_3 : scan19 6134195341 3 = true := by decide +kernel
private theorem ok_6134195341_7 : scan19 6134195341 7 = true := by decide +kernel
private theorem ok_6134195341_8 : scan19 6134195341 8 = true := by decide +kernel
private theorem ok_6134195341_9 : scan19 6134195341 9 = true := by decide +kernel
private theorem ok_6134195341_12 : scan19 6134195341 12 = true := by decide +kernel
private theorem ok_6134195341_17 : scan19 6134195341 17 = true := by decide +kernel
private theorem ok_6134195341 : scan restMasks prefixMod 6134195341 = true := by
  apply scan_of_t19 6134195341
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6134195341_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6134195341_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6134195341_7
  · exact ok_6134195341_8
  · exact ok_6134195341_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6134195341_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6134195341_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6145333741_3 : scan19 6145333741 3 = true := by decide +kernel
private theorem ok_6145333741_4 : scan19 6145333741 4 = true := by decide +kernel
private theorem ok_6145333741_5 : scan19 6145333741 5 = true := by decide +kernel
private theorem ok_6145333741_8 : scan19 6145333741 8 = true := by decide +kernel
private theorem ok_6145333741_13 : scan19 6145333741 13 = true := by decide +kernel
private theorem ok_6145333741_15 : scan19 6145333741 15 = true := by decide +kernel
private theorem ok_6145333741_18 : scan19 6145333741 18 = true := by decide +kernel
private theorem ok_6145333741 : scan restMasks prefixMod 6145333741 = true := by
  apply scan_of_t19 6145333741
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6145333741_3
  · exact ok_6145333741_4
  · exact ok_6145333741_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6145333741_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6145333741_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6145333741_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6145333741_18
private theorem ok_6158142901_2 : scan19 6158142901 2 = true := by decide +kernel
private theorem ok_6158142901_6 : scan19 6158142901 6 = true := by decide +kernel
private theorem ok_6158142901_7 : scan19 6158142901 7 = true := by decide +kernel
private theorem ok_6158142901_8 : scan19 6158142901 8 = true := by decide +kernel
private theorem ok_6158142901_11 : scan19 6158142901 11 = true := by decide +kernel
private theorem ok_6158142901_16 : scan19 6158142901 16 = true := by decide +kernel
private theorem ok_6158142901_18 : scan19 6158142901 18 = true := by decide +kernel
private theorem ok_6158142901 : scan restMasks prefixMod 6158142901 = true := by
  apply scan_of_t19 6158142901
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6158142901_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6158142901_6
  · exact ok_6158142901_7
  · exact ok_6158142901_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6158142901_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6158142901_16
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6158142901_18
private theorem ok_6160370581_0 : scan19 6160370581 0 = true := by decide +kernel
private theorem ok_6160370581_2 : scan19 6160370581 2 = true := by decide +kernel
private theorem ok_6160370581_5 : scan19 6160370581 5 = true := by decide +kernel
private theorem ok_6160370581_9 : scan19 6160370581 9 = true := by decide +kernel
private theorem ok_6160370581_10 : scan19 6160370581 10 = true := by decide +kernel
private theorem ok_6160370581_11 : scan19 6160370581 11 = true := by decide +kernel
private theorem ok_6160370581_14 : scan19 6160370581 14 = true := by decide +kernel
private theorem ok_6160370581 : scan restMasks prefixMod 6160370581 = true := by
  apply scan_of_t19 6160370581
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6160370581_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6160370581_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6160370581_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6160370581_9
  · exact ok_6160370581_10
  · exact ok_6160370581_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6160370581_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6170952061_0 : scan19 6170952061 0 = true := by decide +kernel
private theorem ok_6170952061_2 : scan19 6170952061 2 = true := by decide +kernel
private theorem ok_6170952061_5 : scan19 6170952061 5 = true := by decide +kernel
private theorem ok_6170952061_9 : scan19 6170952061 9 = true := by decide +kernel
private theorem ok_6170952061_10 : scan19 6170952061 10 = true := by decide +kernel
private theorem ok_6170952061_11 : scan19 6170952061 11 = true := by decide +kernel
private theorem ok_6170952061_14 : scan19 6170952061 14 = true := by decide +kernel
private theorem ok_6170952061 : scan restMasks prefixMod 6170952061 = true := by
  apply scan_of_t19 6170952061
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6170952061_0
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6170952061_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6170952061_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6170952061_9
  · exact ok_6170952061_10
  · exact ok_6170952061_11
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6170952061_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6179027401_1 : scan19 6179027401 1 = true := by decide +kernel
private theorem ok_6179027401_4 : scan19 6179027401 4 = true := by decide +kernel
private theorem ok_6179027401_8 : scan19 6179027401 8 = true := by decide +kernel
private theorem ok_6179027401_9 : scan19 6179027401 9 = true := by decide +kernel
private theorem ok_6179027401_10 : scan19 6179027401 10 = true := by decide +kernel
private theorem ok_6179027401_13 : scan19 6179027401 13 = true := by decide +kernel
private theorem ok_6179027401_18 : scan19 6179027401 18 = true := by decide +kernel
private theorem ok_6179027401 : scan restMasks prefixMod 6179027401 = true := by
  apply scan_of_t19 6179027401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6179027401_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6179027401_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6179027401_8
  · exact ok_6179027401_9
  · exact ok_6179027401_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6179027401_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6179027401_18
private theorem ok_6206038021_0 : scan19 6206038021 0 = true := by decide +kernel
private theorem ok_6206038021_4 : scan19 6206038021 4 = true := by decide +kernel
private theorem ok_6206038021_5 : scan19 6206038021 5 = true := by decide +kernel
private theorem ok_6206038021_6 : scan19 6206038021 6 = true := by decide +kernel
private theorem ok_6206038021_9 : scan19 6206038021 9 = true := by decide +kernel
private theorem ok_6206038021_14 : scan19 6206038021 14 = true := by decide +kernel
private theorem ok_6206038021_16 : scan19 6206038021 16 = true := by decide +kernel
private theorem ok_6206038021 : scan restMasks prefixMod 6206038021 = true := by
  apply scan_of_t19 6206038021
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6206038021_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6206038021_4
  · exact ok_6206038021_5
  · exact ok_6206038021_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6206038021_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6206038021_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6206038021_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6218011801_4 : scan19 6218011801 4 = true := by decide +kernel
private theorem ok_6218011801_6 : scan19 6218011801 6 = true := by decide +kernel
private theorem ok_6218011801_9 : scan19 6218011801 9 = true := by decide +kernel
private theorem ok_6218011801_13 : scan19 6218011801 13 = true := by decide +kernel
private theorem ok_6218011801_14 : scan19 6218011801 14 = true := by decide +kernel
private theorem ok_6218011801_15 : scan19 6218011801 15 = true := by decide +kernel
private theorem ok_6218011801_18 : scan19 6218011801 18 = true := by decide +kernel
private theorem ok_6218011801 : scan restMasks prefixMod 6218011801 = true := by
  apply scan_of_t19 6218011801
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6218011801_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6218011801_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6218011801_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6218011801_13
  · exact ok_6218011801_14
  · exact ok_6218011801_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6218011801_18
private theorem ok_6230820961_2 : scan19 6230820961 2 = true := by decide +kernel
private theorem ok_6230820961_7 : scan19 6230820961 7 = true := by decide +kernel
private theorem ok_6230820961_9 : scan19 6230820961 9 = true := by decide +kernel
private theorem ok_6230820961_12 : scan19 6230820961 12 = true := by decide +kernel
private theorem ok_6230820961_16 : scan19 6230820961 16 = true := by decide +kernel
private theorem ok_6230820961_17 : scan19 6230820961 17 = true := by decide +kernel
private theorem ok_6230820961_18 : scan19 6230820961 18 = true := by decide +kernel
private theorem ok_6230820961 : scan restMasks prefixMod 6230820961 = true := by
  apply scan_of_t19 6230820961
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6230820961_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6230820961_7
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6230820961_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6230820961_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6230820961_16
  · exact ok_6230820961_17
  · exact ok_6230820961_18
private theorem ok_6250870081_1 : scan19 6250870081 1 = true := by decide +kernel
private theorem ok_6250870081_5 : scan19 6250870081 5 = true := by decide +kernel
private theorem ok_6250870081_6 : scan19 6250870081 6 = true := by decide +kernel
private theorem ok_6250870081_7 : scan19 6250870081 7 = true := by decide +kernel
private theorem ok_6250870081_10 : scan19 6250870081 10 = true := by decide +kernel
private theorem ok_6250870081_15 : scan19 6250870081 15 = true := by decide +kernel
private theorem ok_6250870081_17 : scan19 6250870081 17 = true := by decide +kernel
private theorem ok_6250870081 : scan restMasks prefixMod 6250870081 = true := by
  apply scan_of_t19 6250870081
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6250870081_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6250870081_5
  · exact ok_6250870081_6
  · exact ok_6250870081_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6250870081_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6250870081_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6250870081_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6275096101_2 : scan19 6275096101 2 = true := by decide +kernel
private theorem ok_6275096101_3 : scan19 6275096101 3 = true := by decide +kernel
private theorem ok_6275096101_4 : scan19 6275096101 4 = true := by decide +kernel
private theorem ok_6275096101_7 : scan19 6275096101 7 = true := by decide +kernel
private theorem ok_6275096101_12 : scan19 6275096101 12 = true := by decide +kernel
private theorem ok_6275096101_14 : scan19 6275096101 14 = true := by decide +kernel
private theorem ok_6275096101_17 : scan19 6275096101 17 = true := by decide +kernel
private theorem ok_6275096101 : scan restMasks prefixMod 6275096101 = true := by
  apply scan_of_t19 6275096101
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6275096101_2
  · exact ok_6275096101_3
  · exact ok_6275096101_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6275096101_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6275096101_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6275096101_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6275096101_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6294866761_3 : scan19 6294866761 3 = true := by decide +kernel
private theorem ok_6294866761_5 : scan19 6294866761 5 = true := by decide +kernel
private theorem ok_6294866761_8 : scan19 6294866761 8 = true := by decide +kernel
private theorem ok_6294866761_12 : scan19 6294866761 12 = true := by decide +kernel
private theorem ok_6294866761_13 : scan19 6294866761 13 = true := by decide +kernel
private theorem ok_6294866761_14 : scan19 6294866761 14 = true := by decide +kernel
private theorem ok_6294866761_17 : scan19 6294866761 17 = true := by decide +kernel
private theorem ok_6294866761 : scan restMasks prefixMod 6294866761 = true := by
  apply scan_of_t19 6294866761
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6294866761_3
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6294866761_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6294866761_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6294866761_12
  · exact ok_6294866761_13
  · exact ok_6294866761_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6294866761_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6319928161_3 : scan19 6319928161 3 = true := by decide +kernel
private theorem ok_6319928161_4 : scan19 6319928161 4 = true := by decide +kernel
private theorem ok_6319928161_5 : scan19 6319928161 5 = true := by decide +kernel
private theorem ok_6319928161_8 : scan19 6319928161 8 = true := by decide +kernel
private theorem ok_6319928161_13 : scan19 6319928161 13 = true := by decide +kernel
private theorem ok_6319928161_15 : scan19 6319928161 15 = true := by decide +kernel
private theorem ok_6319928161_18 : scan19 6319928161 18 = true := by decide +kernel
private theorem ok_6319928161 : scan restMasks prefixMod 6319928161 = true := by
  apply scan_of_t19 6319928161
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6319928161_3
  · exact ok_6319928161_4
  · exact ok_6319928161_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6319928161_8
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6319928161_13
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6319928161_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6319928161_18
private theorem ok_6327725041_0 : scan19 6327725041 0 = true := by decide +kernel
private theorem ok_6327725041_4 : scan19 6327725041 4 = true := by decide +kernel
private theorem ok_6327725041_5 : scan19 6327725041 5 = true := by decide +kernel
private theorem ok_6327725041_6 : scan19 6327725041 6 = true := by decide +kernel
private theorem ok_6327725041_9 : scan19 6327725041 9 = true := by decide +kernel
private theorem ok_6327725041_14 : scan19 6327725041 14 = true := by decide +kernel
private theorem ok_6327725041_16 : scan19 6327725041 16 = true := by decide +kernel
private theorem ok_6327725041 : scan restMasks prefixMod 6327725041 = true := by
  apply scan_of_t19 6327725041
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6327725041_0
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6327725041_4
  · exact ok_6327725041_5
  · exact ok_6327725041_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6327725041_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6327725041_14
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6327725041_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6339698821_4 : scan19 6339698821 4 = true := by decide +kernel
private theorem ok_6339698821_6 : scan19 6339698821 6 = true := by decide +kernel
private theorem ok_6339698821_9 : scan19 6339698821 9 = true := by decide +kernel
private theorem ok_6339698821_13 : scan19 6339698821 13 = true := by decide +kernel
private theorem ok_6339698821_14 : scan19 6339698821 14 = true := by decide +kernel
private theorem ok_6339698821_15 : scan19 6339698821 15 = true := by decide +kernel
private theorem ok_6339698821_18 : scan19 6339698821 18 = true := by decide +kernel
private theorem ok_6339698821 : scan restMasks prefixMod 6339698821 = true := by
  apply scan_of_t19 6339698821
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6339698821_4
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6339698821_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6339698821_9
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6339698821_13
  · exact ok_6339698821_14
  · exact ok_6339698821_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6339698821_18
private theorem ok_6343875721_2 : scan19 6343875721 2 = true := by decide +kernel
private theorem ok_6343875721_3 : scan19 6343875721 3 = true := by decide +kernel
private theorem ok_6343875721_4 : scan19 6343875721 4 = true := by decide +kernel
private theorem ok_6343875721_7 : scan19 6343875721 7 = true := by decide +kernel
private theorem ok_6343875721_12 : scan19 6343875721 12 = true := by decide +kernel
private theorem ok_6343875721_14 : scan19 6343875721 14 = true := by decide +kernel
private theorem ok_6343875721_17 : scan19 6343875721 17 = true := by decide +kernel
private theorem ok_6343875721 : scan restMasks prefixMod 6343875721 = true := by
  apply scan_of_t19 6343875721
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6343875721_2
  · exact ok_6343875721_3
  · exact ok_6343875721_4
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6343875721_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6343875721_12
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6343875721_14
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6343875721_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6346103401_1 : scan19 6346103401 1 = true := by decide +kernel
private theorem ok_6346103401_5 : scan19 6346103401 5 = true := by decide +kernel
private theorem ok_6346103401_6 : scan19 6346103401 6 = true := by decide +kernel
private theorem ok_6346103401_7 : scan19 6346103401 7 = true := by decide +kernel
private theorem ok_6346103401_10 : scan19 6346103401 10 = true := by decide +kernel
private theorem ok_6346103401_15 : scan19 6346103401 15 = true := by decide +kernel
private theorem ok_6346103401_17 : scan19 6346103401 17 = true := by decide +kernel
private theorem ok_6346103401 : scan restMasks prefixMod 6346103401 = true := by
  apply scan_of_t19 6346103401
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6346103401_1
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6346103401_5
  · exact ok_6346103401_6
  · exact ok_6346103401_7
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6346103401_10
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6346103401_15
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6346103401_17
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6351951061_1 : scan19 6351951061 1 = true := by decide +kernel
private theorem ok_6351951061_2 : scan19 6351951061 2 = true := by decide +kernel
private theorem ok_6351951061_3 : scan19 6351951061 3 = true := by decide +kernel
private theorem ok_6351951061_6 : scan19 6351951061 6 = true := by decide +kernel
private theorem ok_6351951061_11 : scan19 6351951061 11 = true := by decide +kernel
private theorem ok_6351951061_13 : scan19 6351951061 13 = true := by decide +kernel
private theorem ok_6351951061_16 : scan19 6351951061 16 = true := by decide +kernel
private theorem ok_6351951061 : scan restMasks prefixMod 6351951061 = true := by
  apply scan_of_t19 6351951061
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6351951061_1
  · exact ok_6351951061_2
  · exact ok_6351951061_3
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6351951061_6
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6351951061_11
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6351951061_13
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6351951061_16
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
private theorem ok_6391770841_0 : scan19 6391770841 0 = true := by decide +kernel
private theorem ok_6391770841_1 : scan19 6391770841 1 = true := by decide +kernel
private theorem ok_6391770841_2 : scan19 6391770841 2 = true := by decide +kernel
private theorem ok_6391770841_5 : scan19 6391770841 5 = true := by decide +kernel
private theorem ok_6391770841_10 : scan19 6391770841 10 = true := by decide +kernel
private theorem ok_6391770841_12 : scan19 6391770841 12 = true := by decide +kernel
private theorem ok_6391770841_15 : scan19 6391770841 15 = true := by decide +kernel
private theorem ok_6391770841 : scan restMasks prefixMod 6391770841 = true := by
  apply scan_of_t19 6391770841
  intro t ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_6391770841_0
  · exact ok_6391770841_1
  · exact ok_6391770841_2
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6391770841_5
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6391770841_10
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6391770841_12
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · exact ok_6391770841_15
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]
  · simp [scan19, fastBit, prefixMod]

def shardList15 : List ℕ := [5980485421,6010837561,6044531221,6071541841,6083515621,6134195341,6145333741,6158142901,6160370581,6170952061,6179027401,6206038021,6218011801,6230820961,6250870081,6275096101,6294866761,6319928161,6327725041,6339698821,6343875721,6346103401,6351951061,6391770841]
theorem shard15_ok : shardList15.all (scan restMasks prefixMod) = true := by
  simp only [shardList15, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok_5980485421, ok_6010837561, ok_6044531221, ok_6071541841, ok_6083515621, ok_6134195341, ok_6145333741, ok_6158142901, ok_6160370581, ok_6170952061, ok_6179027401, ok_6206038021, ok_6218011801, ok_6230820961, ok_6250870081, ok_6275096101, ok_6294866761, ok_6319928161, ok_6327725041, ok_6339698821, ok_6343875721, ok_6346103401, ok_6351951061, ok_6391770841⟩

end SierpinskiBitmapRange19
