module

public import CertifiedRange
import Checked5704001
import Checked5804001
import Checked5904001
import Checked6004001
import Checked6104001
import Checked6204001
import Checked6304001
import Checked6404001

public section
namespace A154258.SegmentedPrimeCover
theorem range_5704001_6504000 : Covers 196443 5704001 6504000 :=
  (join (b := 6104000) (join (b := 5904000) (join (b := 5804000) B5704001.covers_inputs B5804001.covers_inputs) (join (b := 6004000) B5904001.covers_inputs B6004001.covers_inputs)) (join (b := 6304000) (join (b := 6204000) B6104001.covers_inputs B6204001.covers_inputs) (join (b := 6404000) B6304001.covers_inputs B6404001.covers_inputs)))
#print axioms range_5704001_6504000
end A154258.SegmentedPrimeCover
