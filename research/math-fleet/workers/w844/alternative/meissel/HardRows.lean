import SegmentedRank
import RowEvents

/-! Full arithmetic contributions of the first nonempty geometric row at each endpoint.
The singleton and multiple-factor characterizations are in RowEvents. -/

namespace W844.HardRows

open Finset W844.SegmentedRank

set_option maxHeartbeats 0
set_option maxRecDepth 24000

theorem endpoint1_row :
    ((Icc 1 (11092009835083 / (1823 * 1831) : ℕ)).filter (fun v => ∀ q ∈ Nat.primesLE 1811, ¬ q ∣ v)).card +
    ((Icc 1 (11092009835083 / (1823 * 1847) : ℕ)).filter (fun v => ∀ q ∈ Nat.primesLE 1811, ¬ q ∣ v)).card = 474411 := by
  have valid : H2Masks.PrimeList 1811 (H2WheelF.filt 1812 H2FL.FL) :=
    H2FL.okF (k := 1812) (by decide) (by decide)
  simp only [roughRank (size := 65534) valid (by decide) (by decide) (by decide)]
  decide +kernel

theorem endpoint2_row :
    ((Icc 1 (30110134441897 / (2341 * 2347) : ℕ)).filter (fun v => ∀ q ∈ Nat.primesLE 2339, ¬ q ∣ v)).card = 379171 := by
  have valid : H2Masks.PrimeList 2339 (H2WheelF.filt 2340 H2FL.FL) :=
    H2FL.okF (k := 2340) (by decide) (by decide)
  simp only [roughRank (size := 65534) valid (by decide) (by decide) (by decide)]
  decide +kernel

#print axioms endpoint1_row
#print axioms endpoint2_row

end W844.HardRows
