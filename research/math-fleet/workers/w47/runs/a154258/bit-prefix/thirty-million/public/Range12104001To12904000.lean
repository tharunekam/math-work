module

public import CertifiedRange
import Checked12104001
import Checked12204001
import Checked12304001
import Checked12404001
import Checked12504001
import Checked12604001
import Checked12704001
import Checked12804001

public section
namespace A154258.SegmentedPrimeCover
theorem range_12104001_12904000 : Covers 196443 12104001 12904000 :=
  (join (b := 12504000) (join (b := 12304000) (join (b := 12204000) B12104001.covers_inputs B12204001.covers_inputs) (join (b := 12404000) B12304001.covers_inputs B12404001.covers_inputs)) (join (b := 12704000) (join (b := 12604000) B12504001.covers_inputs B12604001.covers_inputs) (join (b := 12804000) B12704001.covers_inputs B12804001.covers_inputs)))
#print axioms range_12104001_12904000
end A154258.SegmentedPrimeCover
