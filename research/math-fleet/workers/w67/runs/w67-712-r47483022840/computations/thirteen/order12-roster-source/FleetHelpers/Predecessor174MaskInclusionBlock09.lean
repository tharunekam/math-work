import FleetHelpers.ThirteenE174ClassificationLayer00Group009
import FleetHelpers.PredecessorRosters12Data09

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks144 : ThirteenE174ClassificationGroup144.rows.map Parent.mask = b144 := rfl

theorem masks145 : ThirteenE174ClassificationGroup145.rows.map Parent.mask = b145 := rfl

theorem masks146 : ThirteenE174ClassificationGroup146.rows.map Parent.mask = b146 := rfl

theorem masks147 : ThirteenE174ClassificationGroup147.rows.map Parent.mask = b147 := rfl

theorem masks148 : ThirteenE174ClassificationGroup148.rows.map Parent.mask = b148 := rfl

theorem masks149 : ThirteenE174ClassificationGroup149.rows.map Parent.mask = b149 := rfl

theorem masks150 : ThirteenE174ClassificationGroup150.rows.map Parent.mask = b150 := rfl

theorem masks151 : ThirteenE174ClassificationGroup151.rows.map Parent.mask = b151 := rfl

theorem masks152 : ThirteenE174ClassificationGroup152.rows.map Parent.mask = b152 := rfl

theorem masks153 : ThirteenE174ClassificationGroup153.rows.map Parent.mask = b153 := rfl

theorem masks154 : ThirteenE174ClassificationGroup154.rows.map Parent.mask = b154 := rfl

theorem masks155 : ThirteenE174ClassificationGroup155.rows.map Parent.mask = b155 := rfl

theorem masks156 : ThirteenE174ClassificationGroup156.rows.map Parent.mask = b156 := rfl

theorem masks157 : ThirteenE174ClassificationGroup157.rows.map Parent.mask = b157 := rfl

theorem masks158 : ThirteenE174ClassificationGroup158.rows.map Parent.mask = b158 := rfl

theorem masks159 : ThirteenE174ClassificationGroup159.rows.map Parent.mask = b159 := rfl

theorem joined09 : ThirteenE174ClassificationLayer00Group009.rows.map Parent.mask = layer09 := by
  simp only [ThirteenE174ClassificationLayer00Group009.rows,layer09,List.map_append,masks144,masks145,masks146,masks147,masks148,masks149,masks150,masks151,masks152,masks153,masks154,masks155,masks156,masks157,masks158,masks159]

end FleetHelpers.Predecessor174MaskInclusion
