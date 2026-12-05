import FleetHelpers.ThirteenE174ClassificationLayer00Group016
import FleetHelpers.PredecessorRosters12Data16

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks256 : ThirteenE174ClassificationGroup256.rows.map Parent.mask = b256 := rfl

theorem masks257 : ThirteenE174ClassificationGroup257.rows.map Parent.mask = b257 := rfl

theorem masks258 : ThirteenE174ClassificationGroup258.rows.map Parent.mask = b258 := rfl

theorem masks259 : ThirteenE174ClassificationGroup259.rows.map Parent.mask = b259 := rfl

theorem masks260 : ThirteenE174ClassificationGroup260.rows.map Parent.mask = b260 := rfl

theorem masks261 : ThirteenE174ClassificationGroup261.rows.map Parent.mask = b261 := rfl

theorem masks262 : ThirteenE174ClassificationGroup262.rows.map Parent.mask = b262 := rfl

theorem masks263 : ThirteenE174ClassificationGroup263.rows.map Parent.mask = b263 := rfl

theorem masks264 : ThirteenE174ClassificationGroup264.rows.map Parent.mask = b264 := rfl

theorem masks265 : ThirteenE174ClassificationGroup265.rows.map Parent.mask = b265 := rfl

theorem masks266 : ThirteenE174ClassificationGroup266.rows.map Parent.mask = b266 := rfl

theorem masks267 : ThirteenE174ClassificationGroup267.rows.map Parent.mask = b267 := rfl

theorem masks268 : ThirteenE174ClassificationGroup268.rows.map Parent.mask = b268 := rfl

theorem masks269 : ThirteenE174ClassificationGroup269.rows.map Parent.mask = b269 := rfl

theorem masks270 : ThirteenE174ClassificationGroup270.rows.map Parent.mask = b270 := rfl

theorem masks271 : ThirteenE174ClassificationGroup271.rows.map Parent.mask = b271 := rfl

theorem joined16 : ThirteenE174ClassificationLayer00Group016.rows.map Parent.mask = layer16 := by
  simp only [ThirteenE174ClassificationLayer00Group016.rows,layer16,List.map_append,masks256,masks257,masks258,masks259,masks260,masks261,masks262,masks263,masks264,masks265,masks266,masks267,masks268,masks269,masks270,masks271]

end FleetHelpers.Predecessor174MaskInclusion
