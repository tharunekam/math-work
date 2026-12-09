module

public import CertifiedRange
import Checked28104001
import Checked28204001
import Checked28304001
import Checked28404001
import Checked28504001
import Checked28604001
import Checked28704001
import Checked28804001

public section
namespace A154258.SegmentedPrimeCover
theorem range_28104001_28904000 : Covers 196443 28104001 28904000 :=
  (join (b := 28504000) (join (b := 28304000) (join (b := 28204000) B28104001.covers_inputs B28204001.covers_inputs) (join (b := 28404000) B28304001.covers_inputs B28404001.covers_inputs)) (join (b := 28704000) (join (b := 28604000) B28504001.covers_inputs B28604001.covers_inputs) (join (b := 28804000) B28704001.covers_inputs B28804001.covers_inputs)))
#print axioms range_28104001_28904000
end A154258.SegmentedPrimeCover
