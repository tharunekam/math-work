import DenseRightResults
import SpectrumListChecks

namespace Erdos142Interval90.DenseRightSpectrum.Checked
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.DenseRightSpectrum
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem cardinality : entries.length = 2894 := by decide +kernel

#print axioms cardinality
end Erdos142Interval90.DenseRightSpectrum.Checked
