import FleetHelpers.ThirteenE174ClassificationLayer00Group015
import FleetHelpers.PredecessorRosters12Data15

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks240 : ThirteenE174ClassificationGroup240.rows.map Parent.mask = b240 := rfl

theorem masks241 : ThirteenE174ClassificationGroup241.rows.map Parent.mask = b241 := rfl

theorem masks242 : ThirteenE174ClassificationGroup242.rows.map Parent.mask = b242 := rfl

theorem masks243 : ThirteenE174ClassificationGroup243.rows.map Parent.mask = b243 := rfl

theorem masks244 : ThirteenE174ClassificationGroup244.rows.map Parent.mask = b244 := rfl

theorem masks245 : ThirteenE174ClassificationGroup245.rows.map Parent.mask = b245 := rfl

theorem masks246 : ThirteenE174ClassificationGroup246.rows.map Parent.mask = b246 := rfl

theorem masks247 : ThirteenE174ClassificationGroup247.rows.map Parent.mask = b247 := rfl

theorem masks248 : ThirteenE174ClassificationGroup248.rows.map Parent.mask = b248 := rfl

theorem masks249 : ThirteenE174ClassificationGroup249.rows.map Parent.mask = b249 := rfl

theorem masks250 : ThirteenE174ClassificationGroup250.rows.map Parent.mask = b250 := rfl

theorem masks251 : ThirteenE174ClassificationGroup251.rows.map Parent.mask = b251 := rfl

theorem masks252 : ThirteenE174ClassificationGroup252.rows.map Parent.mask = b252 := rfl

theorem masks253 : ThirteenE174ClassificationGroup253.rows.map Parent.mask = b253 := rfl

theorem masks254 : ThirteenE174ClassificationGroup254.rows.map Parent.mask = b254 := rfl

theorem masks255 : ThirteenE174ClassificationGroup255.rows.map Parent.mask = b255 := rfl

theorem joined15 : ThirteenE174ClassificationLayer00Group015.rows.map Parent.mask = layer15 := by
  simp only [ThirteenE174ClassificationLayer00Group015.rows,layer15,List.map_append,masks240,masks241,masks242,masks243,masks244,masks245,masks246,masks247,masks248,masks249,masks250,masks251,masks252,masks253,masks254,masks255]

end FleetHelpers.Predecessor174MaskInclusion
