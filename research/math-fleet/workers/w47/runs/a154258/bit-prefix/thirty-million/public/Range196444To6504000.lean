module

public import CertifiedRange
import Range196444To996443
import Range996444To1796443
import Range1796444To2596443
import Range2596444To3396443
import Range3396444To4104000
import Range4104001To4904000
import Range4904001To5704000
import Range5704001To6504000

public section
namespace A154258.SegmentedPrimeCover
theorem range_196444_6504000 : Covers 196443 196444 6504000 :=
  (join (b := 3396443) (join (b := 1796443) (join (b := 996443) range_196444_996443 range_996444_1796443) (join (b := 2596443) range_1796444_2596443 range_2596444_3396443)) (join (b := 4904000) (join (b := 4104000) range_3396444_4104000 range_4104001_4904000) (join (b := 5704000) range_4904001_5704000 range_5704001_6504000)))
#print axioms range_196444_6504000
end A154258.SegmentedPrimeCover
