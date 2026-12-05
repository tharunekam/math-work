import FleetHelpers.ThirteenE174ClassificationLayer00Group001
import FleetHelpers.PredecessorRosters12Data01

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks016 : ThirteenE174ClassificationGroup016.rows.map Parent.mask = b016 := rfl

theorem masks017 : ThirteenE174ClassificationGroup017.rows.map Parent.mask = b017 := rfl

theorem masks018 : ThirteenE174ClassificationGroup018.rows.map Parent.mask = b018 := rfl

theorem masks019 : ThirteenE174ClassificationGroup019.rows.map Parent.mask = b019 := rfl

theorem masks020 : ThirteenE174ClassificationGroup020.rows.map Parent.mask = b020 := rfl

theorem masks021 : ThirteenE174ClassificationGroup021.rows.map Parent.mask = b021 := rfl

theorem masks022 : ThirteenE174ClassificationGroup022.rows.map Parent.mask = b022 := rfl

theorem masks023 : ThirteenE174ClassificationGroup023.rows.map Parent.mask = b023 := rfl

theorem masks024 : ThirteenE174ClassificationGroup024.rows.map Parent.mask = b024 := rfl

theorem masks025 : ThirteenE174ClassificationGroup025.rows.map Parent.mask = b025 := rfl

theorem masks026 : ThirteenE174ClassificationGroup026.rows.map Parent.mask = b026 := rfl

theorem masks027 : ThirteenE174ClassificationGroup027.rows.map Parent.mask = b027 := rfl

theorem masks028 : ThirteenE174ClassificationGroup028.rows.map Parent.mask = b028 := rfl

theorem masks029 : ThirteenE174ClassificationGroup029.rows.map Parent.mask = b029 := rfl

theorem masks030 : ThirteenE174ClassificationGroup030.rows.map Parent.mask = b030 := rfl

theorem masks031 : ThirteenE174ClassificationGroup031.rows.map Parent.mask = b031 := rfl

theorem joined01 : ThirteenE174ClassificationLayer00Group001.rows.map Parent.mask = layer01 := by
  simp only [ThirteenE174ClassificationLayer00Group001.rows,layer01,List.map_append,masks016,masks017,masks018,masks019,masks020,masks021,masks022,masks023,masks024,masks025,masks026,masks027,masks028,masks029,masks030,masks031]

end FleetHelpers.Predecessor174MaskInclusion
