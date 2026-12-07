import DenseRightResults
import SpectrumListChecks

namespace Erdos142Interval90.DenseRightSpectrum.Checked
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.DenseRightSpectrum
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem maximum_le17 : entries.all (fun entry => decide (entry.maximum ≤ 17)) = true := by
  decide +kernel

theorem all_right_le17 {entry : Entry} (member : entry ∈ entries)
    {s : Nat → Bool} (free : Free s 90) (fixed : mask s 0 45 = entry.left) :
    count s 45 45 ≤ 17 :=
  Nat.le_trans ((exact_entries entry member).1 s free fixed)
    (of_decide_eq_true (List.all_eq_true.mp maximum_le17 entry member))

#print axioms maximum_le17
#print axioms all_right_le17
end Erdos142Interval90.DenseRightSpectrum.Checked
