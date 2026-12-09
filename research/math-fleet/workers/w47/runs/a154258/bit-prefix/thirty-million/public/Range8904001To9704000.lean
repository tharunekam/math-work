module

public import CertifiedRange
import Checked8904001
import Checked9004001
import Checked9104001
import Checked9204001
import Checked9304001
import Checked9404001
import Checked9504001
import Checked9604001

public section
namespace A154258.SegmentedPrimeCover
theorem range_8904001_9704000 : Covers 196443 8904001 9704000 :=
  (join (b := 9304000) (join (b := 9104000) (join (b := 9004000) B8904001.covers_inputs B9004001.covers_inputs) (join (b := 9204000) B9104001.covers_inputs B9204001.covers_inputs)) (join (b := 9504000) (join (b := 9404000) B9304001.covers_inputs B9404001.covers_inputs) (join (b := 9604000) B9504001.covers_inputs B9604001.covers_inputs)))
#print axioms range_8904001_9704000
end A154258.SegmentedPrimeCover
