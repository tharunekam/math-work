import FleetHelpers.ThirteenE174ClassificationLayer00Group003
import FleetHelpers.PredecessorRosters12Data03

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks048 : ThirteenE174ClassificationGroup048.rows.map Parent.mask = b048 := rfl

theorem masks049 : ThirteenE174ClassificationGroup049.rows.map Parent.mask = b049 := rfl

theorem masks050 : ThirteenE174ClassificationGroup050.rows.map Parent.mask = b050 := rfl

theorem masks051 : ThirteenE174ClassificationGroup051.rows.map Parent.mask = b051 := rfl

theorem masks052 : ThirteenE174ClassificationGroup052.rows.map Parent.mask = b052 := rfl

theorem masks053 : ThirteenE174ClassificationGroup053.rows.map Parent.mask = b053 := rfl

theorem masks054 : ThirteenE174ClassificationGroup054.rows.map Parent.mask = b054 := rfl

theorem masks055 : ThirteenE174ClassificationGroup055.rows.map Parent.mask = b055 := rfl

theorem masks056 : ThirteenE174ClassificationGroup056.rows.map Parent.mask = b056 := rfl

theorem masks057 : ThirteenE174ClassificationGroup057.rows.map Parent.mask = b057 := rfl

theorem masks058 : ThirteenE174ClassificationGroup058.rows.map Parent.mask = b058 := rfl

theorem masks059 : ThirteenE174ClassificationGroup059.rows.map Parent.mask = b059 := rfl

theorem masks060 : ThirteenE174ClassificationGroup060.rows.map Parent.mask = b060 := rfl

theorem masks061 : ThirteenE174ClassificationGroup061.rows.map Parent.mask = b061 := rfl

theorem masks062 : ThirteenE174ClassificationGroup062.rows.map Parent.mask = b062 := rfl

theorem masks063 : ThirteenE174ClassificationGroup063.rows.map Parent.mask = b063 := rfl

theorem joined03 : ThirteenE174ClassificationLayer00Group003.rows.map Parent.mask = layer03 := by
  simp only [ThirteenE174ClassificationLayer00Group003.rows,layer03,List.map_append,masks048,masks049,masks050,masks051,masks052,masks053,masks054,masks055,masks056,masks057,masks058,masks059,masks060,masks061,masks062,masks063]

end FleetHelpers.Predecessor174MaskInclusion
