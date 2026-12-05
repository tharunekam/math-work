import FleetHelpers.ThirteenE174ClassificationLayer00Group018
import FleetHelpers.PredecessorRosters12Data18

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks288 : ThirteenE174ClassificationGroup288.rows.map Parent.mask = b288 := rfl

theorem masks289 : ThirteenE174ClassificationGroup289.rows.map Parent.mask = b289 := rfl

theorem masks290 : ThirteenE174ClassificationGroup290.rows.map Parent.mask = b290 := rfl

theorem masks291 : ThirteenE174ClassificationGroup291.rows.map Parent.mask = b291 := rfl

theorem masks292 : ThirteenE174ClassificationGroup292.rows.map Parent.mask = b292 := rfl

theorem masks293 : ThirteenE174ClassificationGroup293.rows.map Parent.mask = b293 := rfl

theorem masks294 : ThirteenE174ClassificationGroup294.rows.map Parent.mask = b294 := rfl

theorem masks295 : ThirteenE174ClassificationGroup295.rows.map Parent.mask = b295 := rfl

theorem masks296 : ThirteenE174ClassificationGroup296.rows.map Parent.mask = b296 := rfl

theorem masks297 : ThirteenE174ClassificationGroup297.rows.map Parent.mask = b297 := rfl

theorem masks298 : ThirteenE174ClassificationGroup298.rows.map Parent.mask = b298 := rfl

theorem masks299 : ThirteenE174ClassificationGroup299.rows.map Parent.mask = b299 := rfl

theorem masks300 : ThirteenE174ClassificationGroup300.rows.map Parent.mask = b300 := rfl

theorem masks301 : ThirteenE174ClassificationGroup301.rows.map Parent.mask = b301 := rfl

theorem masks302 : ThirteenE174ClassificationGroup302.rows.map Parent.mask = b302 := rfl

theorem masks303 : ThirteenE174ClassificationGroup303.rows.map Parent.mask = b303 := rfl

theorem joined18 : ThirteenE174ClassificationLayer00Group018.rows.map Parent.mask = layer18 := by
  simp only [ThirteenE174ClassificationLayer00Group018.rows,layer18,List.map_append,masks288,masks289,masks290,masks291,masks292,masks293,masks294,masks295,masks296,masks297,masks298,masks299,masks300,masks301,masks302,masks303]

end FleetHelpers.Predecessor174MaskInclusion
