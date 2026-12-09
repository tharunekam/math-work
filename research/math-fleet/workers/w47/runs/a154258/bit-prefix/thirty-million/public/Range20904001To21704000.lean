module

public import CertifiedRange
import Checked20904001
import Checked21004001
import Checked21104001
import Checked21204001
import Checked21304001
import Checked21404001
import Checked21504001
import Checked21604001

public section
namespace A154258.SegmentedPrimeCover
theorem range_20904001_21704000 : Covers 196443 20904001 21704000 :=
  (join (b := 21304000) (join (b := 21104000) (join (b := 21004000) B20904001.covers_inputs B21004001.covers_inputs) (join (b := 21204000) B21104001.covers_inputs B21204001.covers_inputs)) (join (b := 21504000) (join (b := 21404000) B21304001.covers_inputs B21404001.covers_inputs) (join (b := 21604000) B21504001.covers_inputs B21604001.covers_inputs)))
#print axioms range_20904001_21704000
end A154258.SegmentedPrimeCover
