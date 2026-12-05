import FleetHelpers.ThirteenE174ClassificationLayer00Group012
import FleetHelpers.PredecessorRosters12Data12

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks192 : ThirteenE174ClassificationGroup192.rows.map Parent.mask = b192 := rfl

theorem masks193 : ThirteenE174ClassificationGroup193.rows.map Parent.mask = b193 := rfl

theorem masks194 : ThirteenE174ClassificationGroup194.rows.map Parent.mask = b194 := rfl

theorem masks195 : ThirteenE174ClassificationGroup195.rows.map Parent.mask = b195 := rfl

theorem masks196 : ThirteenE174ClassificationGroup196.rows.map Parent.mask = b196 := rfl

theorem masks197 : ThirteenE174ClassificationGroup197.rows.map Parent.mask = b197 := rfl

theorem masks198 : ThirteenE174ClassificationGroup198.rows.map Parent.mask = b198 := rfl

theorem masks199 : ThirteenE174ClassificationGroup199.rows.map Parent.mask = b199 := rfl

theorem masks200 : ThirteenE174ClassificationGroup200.rows.map Parent.mask = b200 := rfl

theorem masks201 : ThirteenE174ClassificationGroup201.rows.map Parent.mask = b201 := rfl

theorem masks202 : ThirteenE174ClassificationGroup202.rows.map Parent.mask = b202 := rfl

theorem masks203 : ThirteenE174ClassificationGroup203.rows.map Parent.mask = b203 := rfl

theorem masks204 : ThirteenE174ClassificationGroup204.rows.map Parent.mask = b204 := rfl

theorem masks205 : ThirteenE174ClassificationGroup205.rows.map Parent.mask = b205 := rfl

theorem masks206 : ThirteenE174ClassificationGroup206.rows.map Parent.mask = b206 := rfl

theorem masks207 : ThirteenE174ClassificationGroup207.rows.map Parent.mask = b207 := rfl

theorem joined12 : ThirteenE174ClassificationLayer00Group012.rows.map Parent.mask = layer12 := by
  simp only [ThirteenE174ClassificationLayer00Group012.rows,layer12,List.map_append,masks192,masks193,masks194,masks195,masks196,masks197,masks198,masks199,masks200,masks201,masks202,masks203,masks204,masks205,masks206,masks207]

end FleetHelpers.Predecessor174MaskInclusion
