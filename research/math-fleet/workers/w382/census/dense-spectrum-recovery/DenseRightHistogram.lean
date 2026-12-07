import DenseRightResults
import SpectrumListChecks

namespace Erdos142Interval90.DenseRightSpectrum.Checked
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.DenseRightSpectrum
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem sharp_histogram : [14,15,16,17].map (fun k => entries.countP
    (fun r => decide (count r.left.testBit 0 45 = 23 ∧ r.maximum = k))) =
    [396,1905,582,9] := by decide +kernel

theorem top24 : (entries.filter (fun r => decide (count r.left.testBit 0 45 = 24))).map
    (fun r => (r.left,r.maximum)) = [(31804531573431,15),(32608170874599,14)] := by
  decide +kernel

#print axioms sharp_histogram
#print axioms top24
end Erdos142Interval90.DenseRightSpectrum.Checked
