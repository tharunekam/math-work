module

public import CertifiedRange
import Checked9604001
import Checked9704001
import Checked9804001
import Checked9904001

public section
namespace A154258.SegmentedPrimeCover
theorem range_9604001_10004000 : Covers 196443 9604001 10004000 :=
  (join (b := 9804000) (join (b := 9704000) B9604001.covers_inputs B9704001.covers_inputs) (join (b := 9904000) B9804001.covers_inputs B9904001.covers_inputs))
#print axioms range_9604001_10004000
end A154258.SegmentedPrimeCover
