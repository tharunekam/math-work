module

public import CertifiedRange
import Checked8004001
import Checked8104001
import Checked8204001
import Checked8304001
import Checked8404001
import Checked8504001
import Checked8604001
import Checked8704001

public section
namespace A154258.SegmentedPrimeCover
theorem range_8004001_8804000 : Covers 196443 8004001 8804000 :=
  (join (b := 8404000) (join (b := 8204000) (join (b := 8104000) B8004001.covers_inputs B8104001.covers_inputs) (join (b := 8304000) B8204001.covers_inputs B8304001.covers_inputs)) (join (b := 8604000) (join (b := 8504000) B8404001.covers_inputs B8504001.covers_inputs) (join (b := 8704000) B8604001.covers_inputs B8704001.covers_inputs)))
#print axioms range_8004001_8804000
end A154258.SegmentedPrimeCover
