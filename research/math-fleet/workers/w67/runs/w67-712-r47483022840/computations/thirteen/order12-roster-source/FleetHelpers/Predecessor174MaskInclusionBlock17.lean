import FleetHelpers.ThirteenE174ClassificationLayer00Group017
import FleetHelpers.PredecessorRosters12Data17

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks272 : ThirteenE174ClassificationGroup272.rows.map Parent.mask = b272 := rfl

theorem masks273 : ThirteenE174ClassificationGroup273.rows.map Parent.mask = b273 := rfl

theorem masks274 : ThirteenE174ClassificationGroup274.rows.map Parent.mask = b274 := rfl

theorem masks275 : ThirteenE174ClassificationGroup275.rows.map Parent.mask = b275 := rfl

theorem masks276 : ThirteenE174ClassificationGroup276.rows.map Parent.mask = b276 := rfl

theorem masks277 : ThirteenE174ClassificationGroup277.rows.map Parent.mask = b277 := rfl

theorem masks278 : ThirteenE174ClassificationGroup278.rows.map Parent.mask = b278 := rfl

theorem masks279 : ThirteenE174ClassificationGroup279.rows.map Parent.mask = b279 := rfl

theorem masks280 : ThirteenE174ClassificationGroup280.rows.map Parent.mask = b280 := rfl

theorem masks281 : ThirteenE174ClassificationGroup281.rows.map Parent.mask = b281 := rfl

theorem masks282 : ThirteenE174ClassificationGroup282.rows.map Parent.mask = b282 := rfl

theorem masks283 : ThirteenE174ClassificationGroup283.rows.map Parent.mask = b283 := rfl

theorem masks284 : ThirteenE174ClassificationGroup284.rows.map Parent.mask = b284 := rfl

theorem masks285 : ThirteenE174ClassificationGroup285.rows.map Parent.mask = b285 := rfl

theorem masks286 : ThirteenE174ClassificationGroup286.rows.map Parent.mask = b286 := rfl

theorem masks287 : ThirteenE174ClassificationGroup287.rows.map Parent.mask = b287 := rfl

theorem joined17 : ThirteenE174ClassificationLayer00Group017.rows.map Parent.mask = layer17 := by
  simp only [ThirteenE174ClassificationLayer00Group017.rows,layer17,List.map_append,masks272,masks273,masks274,masks275,masks276,masks277,masks278,masks279,masks280,masks281,masks282,masks283,masks284,masks285,masks286,masks287]

end FleetHelpers.Predecessor174MaskInclusion
