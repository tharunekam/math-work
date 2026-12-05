import FleetHelpers.ThirteenE174ClassificationLayer00Group013
import FleetHelpers.PredecessorRosters12Data13

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks208 : ThirteenE174ClassificationGroup208.rows.map Parent.mask = b208 := rfl

theorem masks209 : ThirteenE174ClassificationGroup209.rows.map Parent.mask = b209 := rfl

theorem masks210 : ThirteenE174ClassificationGroup210.rows.map Parent.mask = b210 := rfl

theorem masks211 : ThirteenE174ClassificationGroup211.rows.map Parent.mask = b211 := rfl

theorem masks212 : ThirteenE174ClassificationGroup212.rows.map Parent.mask = b212 := rfl

theorem masks213 : ThirteenE174ClassificationGroup213.rows.map Parent.mask = b213 := rfl

theorem masks214 : ThirteenE174ClassificationGroup214.rows.map Parent.mask = b214 := rfl

theorem masks215 : ThirteenE174ClassificationGroup215.rows.map Parent.mask = b215 := rfl

theorem masks216 : ThirteenE174ClassificationGroup216.rows.map Parent.mask = b216 := rfl

theorem masks217 : ThirteenE174ClassificationGroup217.rows.map Parent.mask = b217 := rfl

theorem masks218 : ThirteenE174ClassificationGroup218.rows.map Parent.mask = b218 := rfl

theorem masks219 : ThirteenE174ClassificationGroup219.rows.map Parent.mask = b219 := rfl

theorem masks220 : ThirteenE174ClassificationGroup220.rows.map Parent.mask = b220 := rfl

theorem masks221 : ThirteenE174ClassificationGroup221.rows.map Parent.mask = b221 := rfl

theorem masks222 : ThirteenE174ClassificationGroup222.rows.map Parent.mask = b222 := rfl

theorem masks223 : ThirteenE174ClassificationGroup223.rows.map Parent.mask = b223 := rfl

theorem joined13 : ThirteenE174ClassificationLayer00Group013.rows.map Parent.mask = layer13 := by
  simp only [ThirteenE174ClassificationLayer00Group013.rows,layer13,List.map_append,masks208,masks209,masks210,masks211,masks212,masks213,masks214,masks215,masks216,masks217,masks218,masks219,masks220,masks221,masks222,masks223]

end FleetHelpers.Predecessor174MaskInclusion
