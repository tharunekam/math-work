module

public import CertifiedRange
import Checked16904001
import Checked17004001
import Checked17104001
import Checked17204001
import Checked17304001
import Checked17404001
import Checked17504001
import Checked17604001

public section
namespace A154258.SegmentedPrimeCover
theorem range_16904001_17704000 : Covers 196443 16904001 17704000 :=
  (join (b := 17304000) (join (b := 17104000) (join (b := 17004000) B16904001.covers_inputs B17004001.covers_inputs) (join (b := 17204000) B17104001.covers_inputs B17204001.covers_inputs)) (join (b := 17504000) (join (b := 17404000) B17304001.covers_inputs B17404001.covers_inputs) (join (b := 17604000) B17504001.covers_inputs B17604001.covers_inputs)))
#print axioms range_16904001_17704000
end A154258.SegmentedPrimeCover
