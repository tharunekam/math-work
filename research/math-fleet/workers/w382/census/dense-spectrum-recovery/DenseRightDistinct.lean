import DenseRightResults
import SpectrumListChecks

namespace Erdos142Interval90.DenseRightSpectrum.Checked
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.DenseRightSpectrum
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem distinct : (entries.map Entry.left).Nodup :=
  SpectrumListChecks.sorted_nodup (by decide +kernel)

#print axioms distinct
end Erdos142Interval90.DenseRightSpectrum.Checked
