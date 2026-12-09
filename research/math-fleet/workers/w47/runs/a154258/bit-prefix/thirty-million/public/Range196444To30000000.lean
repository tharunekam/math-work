module

public import CertifiedRange
import Range196444To6504000
import Range6504001To12904000
import Range12904001To19304000
import Range19304001To25704000
import Range25704001To30000000

public section
namespace A154258.SegmentedPrimeCover
theorem range_196444_30000000 : Covers 196443 196444 30000000 :=
  (join (b := 12904000) (join (b := 6504000) range_196444_6504000 range_6504001_12904000) (join (b := 19304000) range_12904001_19304000 (join (b := 25704000) range_19304001_25704000 range_25704001_30000000)))
#print axioms range_196444_30000000
end A154258.SegmentedPrimeCover
