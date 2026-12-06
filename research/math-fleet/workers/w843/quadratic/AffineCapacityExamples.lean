import AffineCapacity

/-! Explicit upper bounds for the canonical covering length from checked wheel budgets. -/

namespace Fleet687.AffineCapacity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem Y_lt_6_through_5 {x : ℕ} (cutoff : x ≤ 5) :
    Erdos687.Y x < 6 := by
  calc
    Erdos687.Y x < 3 * primorial 2 :=
      Y_lt_wheel_window_of_le (z := 2) (H := 3) cutoff (by decide +kernel)
    _ = 6 := by decide +kernel

#print axioms Y_lt_6_through_5

theorem Y_lt_10_through_7 {x : ℕ} (cutoff : x ≤ 7) :
    Erdos687.Y x < 10 := by
  calc
    Erdos687.Y x < 5 * primorial 2 :=
      Y_lt_wheel_window_of_le (z := 2) (H := 5) cutoff (by decide +kernel)
    _ = 10 := by decide +kernel

#print axioms Y_lt_10_through_7

theorem Y_lt_438_through_61 {x : ℕ} (cutoff : x ≤ 61) :
    Erdos687.Y x < 438 := by
  calc
    Erdos687.Y x < 73 * primorial 3 :=
      Y_lt_wheel_window_of_le (z := 3) (H := 73) cutoff (by decide +kernel)
    _ = 438 := by decide +kernel

#print axioms Y_lt_438_through_61

theorem Y_lt_2460_through_137 {x : ℕ} (cutoff : x ≤ 137) :
    Erdos687.Y x < 2460 := by
  calc
    Erdos687.Y x < 82 * primorial 5 :=
      Y_lt_wheel_window_of_le (z := 5) (H := 82) cutoff (by decide +kernel)
    _ = 2460 := by decide +kernel

#print axioms Y_lt_2460_through_137

theorem Y_lt_15450_through_251 {x : ℕ} (cutoff : x ≤ 251) :
    Erdos687.Y x < 15450 := by
  calc
    Erdos687.Y x < 515 * primorial 5 :=
      Y_lt_wheel_window_of_le (z := 5) (H := 515) cutoff (by decide +kernel)
    _ = 15450 := by decide +kernel

#print axioms Y_lt_15450_through_251

theorem Y_lt_139020_through_541 {x : ℕ} (cutoff : x ≤ 541) :
    Erdos687.Y x < 139020 := by
  calc
    Erdos687.Y x < 662 * primorial 7 :=
      Y_lt_wheel_window_of_le (z := 7) (H := 662) cutoff (by decide +kernel)
    _ = 139020 := by decide +kernel

#print axioms Y_lt_139020_through_541

theorem Y_lt_2776620_through_997 {x : ℕ} (cutoff : x ≤ 997) :
    Erdos687.Y x < 2776620 := by
  calc
    Erdos687.Y x < 1202 * primorial 11 :=
      Y_lt_wheel_window_of_le (z := 11) (H := 1202) cutoff (by decide +kernel)
    _ = 2776620 := by decide +kernel

#print axioms Y_lt_2776620_through_997

end Fleet687.AffineCapacity
