module

public import CertifiedRange
import Range25704001To26504000
import Range26504001To27304000
import Range27304001To28104000
import Range28104001To28904000
import Range28904001To29704000
import Range29704001To30000000

public section
namespace A154258.SegmentedPrimeCover
theorem range_25704001_30000000 : Covers 196443 25704001 30000000 :=
  (join (b := 28104000) (join (b := 26504000) range_25704001_26504000 (join (b := 27304000) range_26504001_27304000 range_27304001_28104000)) (join (b := 28904000) range_28104001_28904000 (join (b := 29704000) range_28904001_29704000 range_29704001_30000000)))
#print axioms range_25704001_30000000
end A154258.SegmentedPrimeCover
