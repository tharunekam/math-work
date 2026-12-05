import FleetHelpers.ThirteenE174ClassificationLayer00Group000
import FleetHelpers.PredecessorRosters12Data00

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks000 : ThirteenE174ClassificationGroup000.rows.map Parent.mask = b000 := rfl

theorem masks001 : ThirteenE174ClassificationGroup001.rows.map Parent.mask = b001 := rfl

theorem masks002 : ThirteenE174ClassificationGroup002.rows.map Parent.mask = b002 := rfl

theorem masks003 : ThirteenE174ClassificationGroup003.rows.map Parent.mask = b003 := rfl

theorem masks004 : ThirteenE174ClassificationGroup004.rows.map Parent.mask = b004 := rfl

theorem masks005 : ThirteenE174ClassificationGroup005.rows.map Parent.mask = b005 := rfl

theorem masks006 : ThirteenE174ClassificationGroup006.rows.map Parent.mask = b006 := rfl

theorem masks007 : ThirteenE174ClassificationGroup007.rows.map Parent.mask = b007 := rfl

theorem masks008 : ThirteenE174ClassificationGroup008.rows.map Parent.mask = b008 := rfl

theorem masks009 : ThirteenE174ClassificationGroup009.rows.map Parent.mask = b009 := rfl

theorem masks010 : ThirteenE174ClassificationGroup010.rows.map Parent.mask = b010 := rfl

theorem masks011 : ThirteenE174ClassificationGroup011.rows.map Parent.mask = b011 := rfl

theorem masks012 : ThirteenE174ClassificationGroup012.rows.map Parent.mask = b012 := rfl

theorem masks013 : ThirteenE174ClassificationGroup013.rows.map Parent.mask = b013 := rfl

theorem masks014 : ThirteenE174ClassificationGroup014.rows.map Parent.mask = b014 := rfl

theorem masks015 : ThirteenE174ClassificationGroup015.rows.map Parent.mask = b015 := rfl

theorem joined00 : ThirteenE174ClassificationLayer00Group000.rows.map Parent.mask = layer00 := by
  simp only [ThirteenE174ClassificationLayer00Group000.rows,layer00,List.map_append,masks000,masks001,masks002,masks003,masks004,masks005,masks006,masks007,masks008,masks009,masks010,masks011,masks012,masks013,masks014,masks015]

end FleetHelpers.Predecessor174MaskInclusion
