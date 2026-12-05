import FleetHelpers.ThirteenE174ClassificationLayer00Group006
import FleetHelpers.PredecessorRosters12Data06

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks096 : ThirteenE174ClassificationGroup096.rows.map Parent.mask = b096 := rfl

theorem masks097 : ThirteenE174ClassificationGroup097.rows.map Parent.mask = b097 := rfl

theorem masks098 : ThirteenE174ClassificationGroup098.rows.map Parent.mask = b098 := rfl

theorem masks099 : ThirteenE174ClassificationGroup099.rows.map Parent.mask = b099 := rfl

theorem masks100 : ThirteenE174ClassificationGroup100.rows.map Parent.mask = b100 := rfl

theorem masks101 : ThirteenE174ClassificationGroup101.rows.map Parent.mask = b101 := rfl

theorem masks102 : ThirteenE174ClassificationGroup102.rows.map Parent.mask = b102 := rfl

theorem masks103 : ThirteenE174ClassificationGroup103.rows.map Parent.mask = b103 := rfl

theorem masks104 : ThirteenE174ClassificationGroup104.rows.map Parent.mask = b104 := rfl

theorem masks105 : ThirteenE174ClassificationGroup105.rows.map Parent.mask = b105 := rfl

theorem masks106 : ThirteenE174ClassificationGroup106.rows.map Parent.mask = b106 := rfl

theorem masks107 : ThirteenE174ClassificationGroup107.rows.map Parent.mask = b107 := rfl

theorem masks108 : ThirteenE174ClassificationGroup108.rows.map Parent.mask = b108 := rfl

theorem masks109 : ThirteenE174ClassificationGroup109.rows.map Parent.mask = b109 := rfl

theorem masks110 : ThirteenE174ClassificationGroup110.rows.map Parent.mask = b110 := rfl

theorem masks111 : ThirteenE174ClassificationGroup111.rows.map Parent.mask = b111 := rfl

theorem joined06 : ThirteenE174ClassificationLayer00Group006.rows.map Parent.mask = layer06 := by
  simp only [ThirteenE174ClassificationLayer00Group006.rows,layer06,List.map_append,masks096,masks097,masks098,masks099,masks100,masks101,masks102,masks103,masks104,masks105,masks106,masks107,masks108,masks109,masks110,masks111]

end FleetHelpers.Predecessor174MaskInclusion
