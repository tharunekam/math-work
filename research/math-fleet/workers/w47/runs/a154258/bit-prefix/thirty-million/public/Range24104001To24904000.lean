module

public import CertifiedRange
import Checked24104001
import Checked24204001
import Checked24304001
import Checked24404001
import Checked24504001
import Checked24604001
import Checked24704001
import Checked24804001

public section
namespace A154258.SegmentedPrimeCover
theorem range_24104001_24904000 : Covers 196443 24104001 24904000 :=
  (join (b := 24504000) (join (b := 24304000) (join (b := 24204000) B24104001.covers_inputs B24204001.covers_inputs) (join (b := 24404000) B24304001.covers_inputs B24404001.covers_inputs)) (join (b := 24704000) (join (b := 24604000) B24504001.covers_inputs B24604001.covers_inputs) (join (b := 24804000) B24704001.covers_inputs B24804001.covers_inputs)))
#print axioms range_24104001_24904000
end A154258.SegmentedPrimeCover
