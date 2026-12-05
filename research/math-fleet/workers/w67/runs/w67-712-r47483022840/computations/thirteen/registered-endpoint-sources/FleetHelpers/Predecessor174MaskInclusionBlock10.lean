import FleetHelpers.ThirteenE174ClassificationLayer00Group010
import FleetHelpers.PredecessorRosters12Data10

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks160 : ThirteenE174ClassificationGroup160.rows.map Parent.mask = b160 := rfl

theorem masks161 : ThirteenE174ClassificationGroup161.rows.map Parent.mask = b161 := rfl

theorem masks162 : ThirteenE174ClassificationGroup162.rows.map Parent.mask = b162 := rfl

theorem masks163 : ThirteenE174ClassificationGroup163.rows.map Parent.mask = b163 := rfl

theorem masks164 : ThirteenE174ClassificationGroup164.rows.map Parent.mask = b164 := rfl

theorem masks165 : ThirteenE174ClassificationGroup165.rows.map Parent.mask = b165 := rfl

theorem masks166 : ThirteenE174ClassificationGroup166.rows.map Parent.mask = b166 := rfl

theorem masks167 : ThirteenE174ClassificationGroup167.rows.map Parent.mask = b167 := rfl

theorem masks168 : ThirteenE174ClassificationGroup168.rows.map Parent.mask = b168 := rfl

theorem masks169 : ThirteenE174ClassificationGroup169.rows.map Parent.mask = b169 := rfl

theorem masks170 : ThirteenE174ClassificationGroup170.rows.map Parent.mask = b170 := rfl

theorem masks171 : ThirteenE174ClassificationGroup171.rows.map Parent.mask = b171 := rfl

theorem masks172 : ThirteenE174ClassificationGroup172.rows.map Parent.mask = b172 := rfl

theorem masks173 : ThirteenE174ClassificationGroup173.rows.map Parent.mask = b173 := rfl

theorem masks174 : ThirteenE174ClassificationGroup174.rows.map Parent.mask = b174 := rfl

theorem masks175 : ThirteenE174ClassificationGroup175.rows.map Parent.mask = b175 := rfl

theorem joined10 : ThirteenE174ClassificationLayer00Group010.rows.map Parent.mask = layer10 := by
  simp only [ThirteenE174ClassificationLayer00Group010.rows,layer10,List.map_append,masks160,masks161,masks162,masks163,masks164,masks165,masks166,masks167,masks168,masks169,masks170,masks171,masks172,masks173,masks174,masks175]

end FleetHelpers.Predecessor174MaskInclusion
