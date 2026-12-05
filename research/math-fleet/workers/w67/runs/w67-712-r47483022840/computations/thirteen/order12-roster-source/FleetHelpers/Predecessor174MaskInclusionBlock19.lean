import FleetHelpers.ThirteenE174ClassificationLayer00Group019
import FleetHelpers.PredecessorRosters12Data19

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks304 : ThirteenE174ClassificationGroup304.rows.map Parent.mask = b304 := rfl

theorem masks305 : ThirteenE174ClassificationGroup305.rows.map Parent.mask = b305 := rfl

theorem masks306 : ThirteenE174ClassificationGroup306.rows.map Parent.mask = b306 := rfl

theorem masks307 : ThirteenE174ClassificationGroup307.rows.map Parent.mask = b307 := rfl

theorem masks308 : ThirteenE174ClassificationGroup308.rows.map Parent.mask = b308 := rfl

theorem masks309 : ThirteenE174ClassificationGroup309.rows.map Parent.mask = b309 := rfl

theorem masks310 : ThirteenE174ClassificationGroup310.rows.map Parent.mask = b310 := rfl

theorem joined19 : ThirteenE174ClassificationLayer00Group019.rows.map Parent.mask = layer19 := by
  simp only [ThirteenE174ClassificationLayer00Group019.rows,layer19,tail,List.map_append,masks304,masks305,masks306,masks307,masks308,masks309,masks310]

end FleetHelpers.Predecessor174MaskInclusion
