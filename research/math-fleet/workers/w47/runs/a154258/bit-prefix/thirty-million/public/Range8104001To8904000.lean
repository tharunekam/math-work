module

public import CertifiedRange
import Checked8104001
import Checked8204001
import Checked8304001
import Checked8404001
import Checked8504001
import Checked8604001
import Checked8704001
import Checked8804001

public section
namespace A154258.SegmentedPrimeCover
theorem range_8104001_8904000 : Covers 196443 8104001 8904000 :=
  (join (b := 8504000) (join (b := 8304000) (join (b := 8204000) B8104001.covers_inputs B8204001.covers_inputs) (join (b := 8404000) B8304001.covers_inputs B8404001.covers_inputs)) (join (b := 8704000) (join (b := 8604000) B8504001.covers_inputs B8604001.covers_inputs) (join (b := 8804000) B8704001.covers_inputs B8804001.covers_inputs)))
#print axioms range_8104001_8904000
end A154258.SegmentedPrimeCover
