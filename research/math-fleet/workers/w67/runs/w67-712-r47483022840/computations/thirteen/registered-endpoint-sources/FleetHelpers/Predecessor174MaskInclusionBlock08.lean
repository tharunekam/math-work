import FleetHelpers.ThirteenE174ClassificationLayer00Group008
import FleetHelpers.PredecessorRosters12Data08

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks128 : ThirteenE174ClassificationGroup128.rows.map Parent.mask = b128 := rfl

theorem masks129 : ThirteenE174ClassificationGroup129.rows.map Parent.mask = b129 := rfl

theorem masks130 : ThirteenE174ClassificationGroup130.rows.map Parent.mask = b130 := rfl

theorem masks131 : ThirteenE174ClassificationGroup131.rows.map Parent.mask = b131 := rfl

theorem masks132 : ThirteenE174ClassificationGroup132.rows.map Parent.mask = b132 := rfl

theorem masks133 : ThirteenE174ClassificationGroup133.rows.map Parent.mask = b133 := rfl

theorem masks134 : ThirteenE174ClassificationGroup134.rows.map Parent.mask = b134 := rfl

theorem masks135 : ThirteenE174ClassificationGroup135.rows.map Parent.mask = b135 := rfl

theorem masks136 : ThirteenE174ClassificationGroup136.rows.map Parent.mask = b136 := rfl

theorem masks137 : ThirteenE174ClassificationGroup137.rows.map Parent.mask = b137 := rfl

theorem masks138 : ThirteenE174ClassificationGroup138.rows.map Parent.mask = b138 := rfl

theorem masks139 : ThirteenE174ClassificationGroup139.rows.map Parent.mask = b139 := rfl

theorem masks140 : ThirteenE174ClassificationGroup140.rows.map Parent.mask = b140 := rfl

theorem masks141 : ThirteenE174ClassificationGroup141.rows.map Parent.mask = b141 := rfl

theorem masks142 : ThirteenE174ClassificationGroup142.rows.map Parent.mask = b142 := rfl

theorem masks143 : ThirteenE174ClassificationGroup143.rows.map Parent.mask = b143 := rfl

theorem joined08 : ThirteenE174ClassificationLayer00Group008.rows.map Parent.mask = layer08 := by
  simp only [ThirteenE174ClassificationLayer00Group008.rows,layer08,List.map_append,masks128,masks129,masks130,masks131,masks132,masks133,masks134,masks135,masks136,masks137,masks138,masks139,masks140,masks141,masks142,masks143]

end FleetHelpers.Predecessor174MaskInclusion
