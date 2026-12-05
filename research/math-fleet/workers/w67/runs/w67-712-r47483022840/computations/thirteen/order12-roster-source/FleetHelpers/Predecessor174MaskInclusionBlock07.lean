import FleetHelpers.ThirteenE174ClassificationLayer00Group007
import FleetHelpers.PredecessorRosters12Data07

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks112 : ThirteenE174ClassificationGroup112.rows.map Parent.mask = b112 := rfl

theorem masks113 : ThirteenE174ClassificationGroup113.rows.map Parent.mask = b113 := rfl

theorem masks114 : ThirteenE174ClassificationGroup114.rows.map Parent.mask = b114 := rfl

theorem masks115 : ThirteenE174ClassificationGroup115.rows.map Parent.mask = b115 := rfl

theorem masks116 : ThirteenE174ClassificationGroup116.rows.map Parent.mask = b116 := rfl

theorem masks117 : ThirteenE174ClassificationGroup117.rows.map Parent.mask = b117 := rfl

theorem masks118 : ThirteenE174ClassificationGroup118.rows.map Parent.mask = b118 := rfl

theorem masks119 : ThirteenE174ClassificationGroup119.rows.map Parent.mask = b119 := rfl

theorem masks120 : ThirteenE174ClassificationGroup120.rows.map Parent.mask = b120 := rfl

theorem masks121 : ThirteenE174ClassificationGroup121.rows.map Parent.mask = b121 := rfl

theorem masks122 : ThirteenE174ClassificationGroup122.rows.map Parent.mask = b122 := rfl

theorem masks123 : ThirteenE174ClassificationGroup123.rows.map Parent.mask = b123 := rfl

theorem masks124 : ThirteenE174ClassificationGroup124.rows.map Parent.mask = b124 := rfl

theorem masks125 : ThirteenE174ClassificationGroup125.rows.map Parent.mask = b125 := rfl

theorem masks126 : ThirteenE174ClassificationGroup126.rows.map Parent.mask = b126 := rfl

theorem masks127 : ThirteenE174ClassificationGroup127.rows.map Parent.mask = b127 := rfl

theorem joined07 : ThirteenE174ClassificationLayer00Group007.rows.map Parent.mask = layer07 := by
  simp only [ThirteenE174ClassificationLayer00Group007.rows,layer07,List.map_append,masks112,masks113,masks114,masks115,masks116,masks117,masks118,masks119,masks120,masks121,masks122,masks123,masks124,masks125,masks126,masks127]

end FleetHelpers.Predecessor174MaskInclusion
