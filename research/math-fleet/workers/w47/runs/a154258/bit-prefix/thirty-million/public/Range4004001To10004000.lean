module

public import CertifiedRange
import Range4004001To4804000
import Range4804001To5604000
import Range5604001To6404000
import Range6404001To7204000
import Range7204001To8004000
import Range8004001To8804000
import Range8804001To9604000
import Range9604001To10004000

public section
namespace A154258.SegmentedPrimeCover
theorem range_4004001_10004000 : Covers 196443 4004001 10004000 :=
  (join (b := 7204000) (join (b := 5604000) (join (b := 4804000) range_4004001_4804000 range_4804001_5604000) (join (b := 6404000) range_5604001_6404000 range_6404001_7204000)) (join (b := 8804000) (join (b := 8004000) range_7204001_8004000 range_8004001_8804000) (join (b := 9604000) range_8804001_9604000 range_9604001_10004000)))
#print axioms range_4004001_10004000
end A154258.SegmentedPrimeCover
