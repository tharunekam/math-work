import FleetHelpers.ThirteenE174ClassificationLayer00Group005
import FleetHelpers.PredecessorRosters12Data05

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks080 : ThirteenE174ClassificationGroup080.rows.map Parent.mask = b080 := rfl

theorem masks081 : ThirteenE174ClassificationGroup081.rows.map Parent.mask = b081 := rfl

theorem masks082 : ThirteenE174ClassificationGroup082.rows.map Parent.mask = b082 := rfl

theorem masks083 : ThirteenE174ClassificationGroup083.rows.map Parent.mask = b083 := rfl

theorem masks084 : ThirteenE174ClassificationGroup084.rows.map Parent.mask = b084 := rfl

theorem masks085 : ThirteenE174ClassificationGroup085.rows.map Parent.mask = b085 := rfl

theorem masks086 : ThirteenE174ClassificationGroup086.rows.map Parent.mask = b086 := rfl

theorem masks087 : ThirteenE174ClassificationGroup087.rows.map Parent.mask = b087 := rfl

theorem masks088 : ThirteenE174ClassificationGroup088.rows.map Parent.mask = b088 := rfl

theorem masks089 : ThirteenE174ClassificationGroup089.rows.map Parent.mask = b089 := rfl

theorem masks090 : ThirteenE174ClassificationGroup090.rows.map Parent.mask = b090 := rfl

theorem masks091 : ThirteenE174ClassificationGroup091.rows.map Parent.mask = b091 := rfl

theorem masks092 : ThirteenE174ClassificationGroup092.rows.map Parent.mask = b092 := rfl

theorem masks093 : ThirteenE174ClassificationGroup093.rows.map Parent.mask = b093 := rfl

theorem masks094 : ThirteenE174ClassificationGroup094.rows.map Parent.mask = b094 := rfl

theorem masks095 : ThirteenE174ClassificationGroup095.rows.map Parent.mask = b095 := rfl

theorem joined05 : ThirteenE174ClassificationLayer00Group005.rows.map Parent.mask = layer05 := by
  simp only [ThirteenE174ClassificationLayer00Group005.rows,layer05,List.map_append,masks080,masks081,masks082,masks083,masks084,masks085,masks086,masks087,masks088,masks089,masks090,masks091,masks092,masks093,masks094,masks095]

end FleetHelpers.Predecessor174MaskInclusion
