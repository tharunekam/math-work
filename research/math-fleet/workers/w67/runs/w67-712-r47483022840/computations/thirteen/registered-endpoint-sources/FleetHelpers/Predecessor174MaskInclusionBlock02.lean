import FleetHelpers.ThirteenE174ClassificationLayer00Group002
import FleetHelpers.PredecessorRosters12Data02

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks032 : ThirteenE174ClassificationGroup032.rows.map Parent.mask = b032 := rfl

theorem masks033 : ThirteenE174ClassificationGroup033.rows.map Parent.mask = b033 := rfl

theorem masks034 : ThirteenE174ClassificationGroup034.rows.map Parent.mask = b034 := rfl

theorem masks035 : ThirteenE174ClassificationGroup035.rows.map Parent.mask = b035 := rfl

theorem masks036 : ThirteenE174ClassificationGroup036.rows.map Parent.mask = b036 := rfl

theorem masks037 : ThirteenE174ClassificationGroup037.rows.map Parent.mask = b037 := rfl

theorem masks038 : ThirteenE174ClassificationGroup038.rows.map Parent.mask = b038 := rfl

theorem masks039 : ThirteenE174ClassificationGroup039.rows.map Parent.mask = b039 := rfl

theorem masks040 : ThirteenE174ClassificationGroup040.rows.map Parent.mask = b040 := rfl

theorem masks041 : ThirteenE174ClassificationGroup041.rows.map Parent.mask = b041 := rfl

theorem masks042 : ThirteenE174ClassificationGroup042.rows.map Parent.mask = b042 := rfl

theorem masks043 : ThirteenE174ClassificationGroup043.rows.map Parent.mask = b043 := rfl

theorem masks044 : ThirteenE174ClassificationGroup044.rows.map Parent.mask = b044 := rfl

theorem masks045 : ThirteenE174ClassificationGroup045.rows.map Parent.mask = b045 := rfl

theorem masks046 : ThirteenE174ClassificationGroup046.rows.map Parent.mask = b046 := rfl

theorem masks047 : ThirteenE174ClassificationGroup047.rows.map Parent.mask = b047 := rfl

theorem joined02 : ThirteenE174ClassificationLayer00Group002.rows.map Parent.mask = layer02 := by
  simp only [ThirteenE174ClassificationLayer00Group002.rows,layer02,List.map_append,masks032,masks033,masks034,masks035,masks036,masks037,masks038,masks039,masks040,masks041,masks042,masks043,masks044,masks045,masks046,masks047]

end FleetHelpers.Predecessor174MaskInclusion
