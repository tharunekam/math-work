module

public import CertifiedRange
import Checked4104001
import Checked4204001
import Checked4304001
import Checked4404001
import Checked4504001
import Checked4604001
import Checked4704001
import Checked4804001

public section
namespace A154258.SegmentedPrimeCover
theorem range_4104001_4904000 : Covers 196443 4104001 4904000 :=
  (join (b := 4504000) (join (b := 4304000) (join (b := 4204000) B4104001.covers_inputs B4204001.covers_inputs) (join (b := 4404000) B4304001.covers_inputs B4404001.covers_inputs)) (join (b := 4704000) (join (b := 4604000) B4504001.covers_inputs B4604001.covers_inputs) (join (b := 4804000) B4704001.covers_inputs B4804001.covers_inputs)))
#print axioms range_4104001_4904000
end A154258.SegmentedPrimeCover
