module

public import CertifiedRange
import Range6504001To7304000
import Range7304001To8104000
import Range8104001To8904000
import Range8904001To9704000
import Range9704001To10504000
import Range10504001To11304000
import Range11304001To12104000
import Range12104001To12904000

public section
namespace A154258.SegmentedPrimeCover
theorem range_6504001_12904000 : Covers 196443 6504001 12904000 :=
  (join (b := 9704000) (join (b := 8104000) (join (b := 7304000) range_6504001_7304000 range_7304001_8104000) (join (b := 8904000) range_8104001_8904000 range_8904001_9704000)) (join (b := 11304000) (join (b := 10504000) range_9704001_10504000 range_10504001_11304000) (join (b := 12104000) range_11304001_12104000 range_12104001_12904000)))
#print axioms range_6504001_12904000
end A154258.SegmentedPrimeCover
