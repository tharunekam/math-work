module

public import CertifiedRange
import Checked20104001
import Checked20204001
import Checked20304001
import Checked20404001
import Checked20504001
import Checked20604001
import Checked20704001
import Checked20804001

public section
namespace A154258.SegmentedPrimeCover
theorem range_20104001_20904000 : Covers 196443 20104001 20904000 :=
  (join (b := 20504000) (join (b := 20304000) (join (b := 20204000) B20104001.covers_inputs B20204001.covers_inputs) (join (b := 20404000) B20304001.covers_inputs B20404001.covers_inputs)) (join (b := 20704000) (join (b := 20604000) B20504001.covers_inputs B20604001.covers_inputs) (join (b := 20804000) B20704001.covers_inputs B20804001.covers_inputs)))
#print axioms range_20104001_20904000
end A154258.SegmentedPrimeCover
