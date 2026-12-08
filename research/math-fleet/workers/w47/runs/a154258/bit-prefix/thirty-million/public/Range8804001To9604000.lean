module

public import CertifiedRange
import Checked8804001
import Checked8904001
import Checked9004001
import Checked9104001
import Checked9204001
import Checked9304001
import Checked9404001
import Checked9504001

public section
namespace A154258.SegmentedPrimeCover
theorem range_8804001_9604000 : Covers 196443 8804001 9604000 :=
  (join (b := 9204000) (join (b := 9004000) (join (b := 8904000) B8804001.covers_inputs B8904001.covers_inputs) (join (b := 9104000) B9004001.covers_inputs B9104001.covers_inputs)) (join (b := 9404000) (join (b := 9304000) B9204001.covers_inputs B9304001.covers_inputs) (join (b := 9504000) B9404001.covers_inputs B9504001.covers_inputs)))
#print axioms range_8804001_9604000
end A154258.SegmentedPrimeCover
