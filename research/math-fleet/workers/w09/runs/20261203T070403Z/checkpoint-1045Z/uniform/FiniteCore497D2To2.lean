import CoreResult

namespace MO121687.FiniteGrid
open MO121687.TopBox
open MO121687.GridDP
set_option maxHeartbeats 0
set_option maxRecDepth 10000000

private def b497d2W : Grid := fun i j =>
  (weight r497.us i : ℤ)*weight r497.vs j*cachedGap 39 2 (0+i) (0+j)
private def b497d2P0 : Array ℤ := Array.replicate 28 0
private theorem b497d2H0 : Fast.rows 27 b497d2W 0 = b497d2P0 := rfl
private def b497d2P1 : Array ℤ := Array.replicate 28 0
private theorem b497d2H1 : Fast.rows 27 b497d2W 1 = b497d2P1 := by
  change (Fast.scan 27 (b497d2W 0) (Fast.rows 27 b497d2W 0) 27).values = _
  rw [b497d2H0] <;> decide +kernel
private def b497d2P2 : Array ℤ := Array.replicate 28 0
private theorem b497d2H2 : Fast.rows 27 b497d2W 2 = b497d2P2 := by
  change (Fast.scan 27 (b497d2W 1) (Fast.rows 27 b497d2W 1) 27).values = _
  rw [b497d2H1] <;> decide +kernel
private def b497d2P3 : Array ℤ := Array.replicate 28 0
private theorem b497d2H3 : Fast.rows 27 b497d2W 3 = b497d2P3 := by
  change (Fast.scan 27 (b497d2W 2) (Fast.rows 27 b497d2W 2) 27).values = _
  rw [b497d2H2] <;> decide +kernel
private def b497d2P4 : Array ℤ := Array.replicate 28 0
private theorem b497d2H4 : Fast.rows 27 b497d2W 4 = b497d2P4 := by
  change (Fast.scan 27 (b497d2W 3) (Fast.rows 27 b497d2W 3) 27).values = _
  rw [b497d2H3] <;> decide +kernel
private def b497d2P5 : Array ℤ := Array.replicate 28 0
private theorem b497d2H5 : Fast.rows 27 b497d2W 5 = b497d2P5 := by
  change (Fast.scan 27 (b497d2W 4) (Fast.rows 27 b497d2W 4) 27).values = _
  rw [b497d2H4] <;> decide +kernel
private def b497d2P6 : Array ℤ := Array.replicate 28 0
private theorem b497d2H6 : Fast.rows 27 b497d2W 6 = b497d2P6 := by
  change (Fast.scan 27 (b497d2W 5) (Fast.rows 27 b497d2W 5) 27).values = _
  rw [b497d2H5] <;> decide +kernel
private def b497d2P7 : Array ℤ := Array.replicate 28 0
private theorem b497d2H7 : Fast.rows 27 b497d2W 7 = b497d2P7 := by
  change (Fast.scan 27 (b497d2W 6) (Fast.rows 27 b497d2W 6) 27).values = _
  rw [b497d2H6] <;> decide +kernel
private def b497d2P8 : Array ℤ := Array.replicate 28 0
private theorem b497d2H8 : Fast.rows 27 b497d2W 8 = b497d2P8 := by
  change (Fast.scan 27 (b497d2W 7) (Fast.rows 27 b497d2W 7) 27).values = _
  rw [b497d2H7] <;> decide +kernel
private def b497d2P9 : Array ℤ := Array.replicate 28 0
private theorem b497d2H9 : Fast.rows 27 b497d2W 9 = b497d2P9 := by
  change (Fast.scan 27 (b497d2W 8) (Fast.rows 27 b497d2W 8) 27).values = _
  rw [b497d2H8] <;> decide +kernel
private def b497d2P10 : Array ℤ := Array.replicate 28 0
private theorem b497d2H10 : Fast.rows 27 b497d2W 10 = b497d2P10 := by
  change (Fast.scan 27 (b497d2W 9) (Fast.rows 27 b497d2W 9) 27).values = _
  rw [b497d2H9] <;> decide +kernel
private def b497d2P11 : Array ℤ := Array.replicate 28 0
private theorem b497d2H11 : Fast.rows 27 b497d2W 11 = b497d2P11 := by
  change (Fast.scan 27 (b497d2W 10) (Fast.rows 27 b497d2W 10) 27).values = _
  rw [b497d2H10] <;> decide +kernel
private def b497d2P12 : Array ℤ := Array.replicate 28 0
private theorem b497d2H12 : Fast.rows 27 b497d2W 12 = b497d2P12 := by
  change (Fast.scan 27 (b497d2W 11) (Fast.rows 27 b497d2W 11) 27).values = _
  rw [b497d2H11] <;> decide +kernel
private def b497d2P13 : Array ℤ := Array.replicate 28 0
private theorem b497d2H13 : Fast.rows 27 b497d2W 13 = b497d2P13 := by
  change (Fast.scan 27 (b497d2W 12) (Fast.rows 27 b497d2W 12) 27).values = _
  rw [b497d2H12] <;> decide +kernel
private def b497d2P14 : Array ℤ := Array.replicate 28 0
private theorem b497d2H14 : Fast.rows 27 b497d2W 14 = b497d2P14 := by
  change (Fast.scan 27 (b497d2W 13) (Fast.rows 27 b497d2W 13) 27).values = _
  rw [b497d2H13] <;> decide +kernel
private def b497d2P15 : Array ℤ := Array.replicate 28 0
private theorem b497d2H15 : Fast.rows 27 b497d2W 15 = b497d2P15 := by
  change (Fast.scan 27 (b497d2W 14) (Fast.rows 27 b497d2W 14) 27).values = _
  rw [b497d2H14] <;> decide +kernel
private def b497d2P16 : Array ℤ := Array.replicate 28 0
private theorem b497d2H16 : Fast.rows 27 b497d2W 16 = b497d2P16 := by
  change (Fast.scan 27 (b497d2W 15) (Fast.rows 27 b497d2W 15) 27).values = _
  rw [b497d2H15] <;> decide +kernel
private def b497d2P17 : Array ℤ := Array.replicate 28 0
private theorem b497d2H17 : Fast.rows 27 b497d2W 17 = b497d2P17 := by
  change (Fast.scan 27 (b497d2W 16) (Fast.rows 27 b497d2W 16) 27).values = _
  rw [b497d2H16] <;> decide +kernel
private def b497d2P18 : Array ℤ := Array.replicate 28 0
private theorem b497d2H18 : Fast.rows 27 b497d2W 18 = b497d2P18 := by
  change (Fast.scan 27 (b497d2W 17) (Fast.rows 27 b497d2W 17) 27).values = _
  rw [b497d2H17] <;> decide +kernel
private def b497d2P19 : Array ℤ := Array.replicate 28 0
private theorem b497d2H19 : Fast.rows 27 b497d2W 19 = b497d2P19 := by
  change (Fast.scan 27 (b497d2W 18) (Fast.rows 27 b497d2W 18) 27).values = _
  rw [b497d2H18] <;> decide +kernel
private def b497d2P20 : Array ℤ := Array.replicate 28 0
private theorem b497d2H20 : Fast.rows 27 b497d2W 20 = b497d2P20 := by
  change (Fast.scan 27 (b497d2W 19) (Fast.rows 27 b497d2W 19) 27).values = _
  rw [b497d2H19] <;> decide +kernel
private def b497d2P21 : Array ℤ := Array.replicate 28 0
private theorem b497d2H21 : Fast.rows 27 b497d2W 21 = b497d2P21 := by
  change (Fast.scan 27 (b497d2W 20) (Fast.rows 27 b497d2W 20) 27).values = _
  rw [b497d2H20] <;> decide +kernel
private def b497d2P22 : Array ℤ := Array.replicate 28 0
private theorem b497d2H22 : Fast.rows 27 b497d2W 22 = b497d2P22 := by
  change (Fast.scan 27 (b497d2W 21) (Fast.rows 27 b497d2W 21) 27).values = _
  rw [b497d2H21] <;> decide +kernel
private def b497d2P23 : Array ℤ := Array.replicate 28 0
private theorem b497d2H23 : Fast.rows 27 b497d2W 23 = b497d2P23 := by
  change (Fast.scan 27 (b497d2W 22) (Fast.rows 27 b497d2W 22) 27).values = _
  rw [b497d2H22] <;> decide +kernel
private def b497d2P24 : Array ℤ := Array.replicate 28 0
private theorem b497d2H24 : Fast.rows 27 b497d2W 24 = b497d2P24 := by
  change (Fast.scan 27 (b497d2W 23) (Fast.rows 27 b497d2W 23) 27).values = _
  rw [b497d2H23] <;> decide +kernel
private def b497d2P25 : Array ℤ := Array.replicate 28 0
private theorem b497d2H25 : Fast.rows 27 b497d2W 25 = b497d2P25 := by
  change (Fast.scan 27 (b497d2W 24) (Fast.rows 27 b497d2W 24) 27).values = _
  rw [b497d2H24] <;> decide +kernel
private def b497d2P26 : Array ℤ := Array.replicate 28 0
private theorem b497d2H26 : Fast.rows 27 b497d2W 26 = b497d2P26 := by
  change (Fast.scan 27 (b497d2W 25) (Fast.rows 27 b497d2W 25) 27).values = _
  rw [b497d2H25] <;> decide +kernel
private def b497d2P27 : Array ℤ := Array.replicate 28 0
private theorem b497d2H27 : Fast.rows 27 b497d2W 27 = b497d2P27 := by
  change (Fast.scan 27 (b497d2W 26) (Fast.rows 27 b497d2W 26) 27).values = _
  rw [b497d2H26] <;> decide +kernel
private def b497d2P28 : Array ℤ := Array.replicate 28 0
private theorem b497d2H28 : Fast.rows 27 b497d2W 28 = b497d2P28 := by
  change (Fast.scan 27 (b497d2W 27) (Fast.rows 27 b497d2W 27) 27).values = _
  rw [b497d2H27] <;> decide +kernel
private def b497d2P29 : Array ℤ := Array.replicate 28 0
private theorem b497d2H29 : Fast.rows 27 b497d2W 29 = b497d2P29 := by
  change (Fast.scan 27 (b497d2W 28) (Fast.rows 27 b497d2W 28) 27).values = _
  rw [b497d2H28] <;> decide +kernel
private def b497d2P30 : Array ℤ := Array.replicate 28 0
private theorem b497d2H30 : Fast.rows 27 b497d2W 30 = b497d2P30 := by
  change (Fast.scan 27 (b497d2W 29) (Fast.rows 27 b497d2W 29) 27).values = _
  rw [b497d2H29] <;> decide +kernel
private def b497d2P31 : Array ℤ := Array.replicate 28 0
private theorem b497d2H31 : Fast.rows 27 b497d2W 31 = b497d2P31 := by
  change (Fast.scan 27 (b497d2W 30) (Fast.rows 27 b497d2W 30) 27).values = _
  rw [b497d2H30] <;> decide +kernel
private def b497d2P32 : Array ℤ := Array.replicate 28 0
private theorem b497d2H32 : Fast.rows 27 b497d2W 32 = b497d2P32 := by
  change (Fast.scan 27 (b497d2W 31) (Fast.rows 27 b497d2W 31) 27).values = _
  rw [b497d2H31] <;> decide +kernel
theorem cert_497_2 : coreCheck r497 2 = true := by
  change decide (0 ≤ Fast.read (Fast.rows 27 b497d2W 32) 27) = true
  rw [b497d2H32] <;> decide +kernel
end MO121687.FiniteGrid
