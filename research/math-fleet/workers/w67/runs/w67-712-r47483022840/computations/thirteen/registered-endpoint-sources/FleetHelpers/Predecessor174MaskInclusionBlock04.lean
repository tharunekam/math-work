import FleetHelpers.ThirteenE174ClassificationLayer00Group004
import FleetHelpers.PredecessorRosters12Data04

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks064 : ThirteenE174ClassificationGroup064.rows.map Parent.mask = b064 := rfl

theorem masks065 : ThirteenE174ClassificationGroup065.rows.map Parent.mask = b065 := rfl

theorem masks066 : ThirteenE174ClassificationGroup066.rows.map Parent.mask = b066 := rfl

theorem masks067 : ThirteenE174ClassificationGroup067.rows.map Parent.mask = b067 := rfl

theorem masks068 : ThirteenE174ClassificationGroup068.rows.map Parent.mask = b068 := rfl

theorem masks069 : ThirteenE174ClassificationGroup069.rows.map Parent.mask = b069 := rfl

theorem masks070 : ThirteenE174ClassificationGroup070.rows.map Parent.mask = b070 := rfl

theorem masks071 : ThirteenE174ClassificationGroup071.rows.map Parent.mask = b071 := rfl

theorem masks072 : ThirteenE174ClassificationGroup072.rows.map Parent.mask = b072 := rfl

theorem masks073 : ThirteenE174ClassificationGroup073.rows.map Parent.mask = b073 := rfl

theorem masks074 : ThirteenE174ClassificationGroup074.rows.map Parent.mask = b074 := rfl

theorem masks075 : ThirteenE174ClassificationGroup075.rows.map Parent.mask = b075 := rfl

theorem masks076 : ThirteenE174ClassificationGroup076.rows.map Parent.mask = b076 := rfl

theorem masks077 : ThirteenE174ClassificationGroup077.rows.map Parent.mask = b077 := rfl

theorem masks078 : ThirteenE174ClassificationGroup078.rows.map Parent.mask = b078 := rfl

theorem masks079 : ThirteenE174ClassificationGroup079.rows.map Parent.mask = b079 := rfl

theorem joined04 : ThirteenE174ClassificationLayer00Group004.rows.map Parent.mask = layer04 := by
  simp only [ThirteenE174ClassificationLayer00Group004.rows,layer04,List.map_append,masks064,masks065,masks066,masks067,masks068,masks069,masks070,masks071,masks072,masks073,masks074,masks075,masks076,masks077,masks078,masks079]

end FleetHelpers.Predecessor174MaskInclusion
