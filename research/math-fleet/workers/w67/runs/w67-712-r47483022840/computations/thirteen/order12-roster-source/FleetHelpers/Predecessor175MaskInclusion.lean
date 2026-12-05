import FleetHelpers.PredecessorRosters12
import FleetHelpers.ThirteenE175Classification
import FleetHelpers.Predecessor175MaskInclusionBlock00

namespace FleetHelpers.Predecessor175MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks : ThirteenE175Classification.rows.map Parent.mask = upper12 := by
  simp only [ThirteenE175Classification.rows,upper12,List.map_append,masks000,masks001,masks002,masks003,masks004,masks005]

theorem included135 (i b : Nat) (h : r135[i]? = some b) :
    b ∈ ThirteenE175Classification.rows.map Parent.mask := by
  have hpart : b ∈ r135 := List.mem_of_getElem? h
  have hcat : b ∈ upper12.take 89 ++ upper12.drop 89 :=
    List.mem_append.mpr (Or.inl hpart)
  have hb : b ∈ upper12 := by simpa only [List.take_append_drop] using hcat
  rw [masks]
  exact hb

theorem included136 (i b : Nat) (h : r136[i]? = some b) :
    b ∈ ThirteenE175Classification.rows.map Parent.mask := by
  have hpart : b ∈ r136 := List.mem_of_getElem? h
  have hcat : b ∈ upper12.take 89 ++ upper12.drop 89 :=
    List.mem_append.mpr (Or.inr hpart)
  have hb : b ∈ upper12 := by simpa only [List.take_append_drop] using hcat
  rw [masks]
  exact hb


end FleetHelpers.Predecessor175MaskInclusion
