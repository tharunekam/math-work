module

public import CertifiedRange
import Checked16104001
import Checked16204001
import Checked16304001
import Checked16404001
import Checked16504001
import Checked16604001
import Checked16704001
import Checked16804001

public section
namespace A154258.SegmentedPrimeCover
theorem range_16104001_16904000 : Covers 196443 16104001 16904000 :=
  (join (b := 16504000) (join (b := 16304000) (join (b := 16204000) B16104001.covers_inputs B16204001.covers_inputs) (join (b := 16404000) B16304001.covers_inputs B16404001.covers_inputs)) (join (b := 16704000) (join (b := 16604000) B16504001.covers_inputs B16604001.covers_inputs) (join (b := 16804000) B16704001.covers_inputs B16804001.covers_inputs)))
#print axioms range_16104001_16904000
end A154258.SegmentedPrimeCover
