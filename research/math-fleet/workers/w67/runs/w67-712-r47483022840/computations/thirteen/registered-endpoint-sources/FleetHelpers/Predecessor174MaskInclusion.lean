import FleetHelpers.PredecessorRosters12
import FleetHelpers.ThirteenE174Classification
import FleetHelpers.Predecessor174MaskInclusionBlock00
import FleetHelpers.Predecessor174MaskInclusionBlock01
import FleetHelpers.Predecessor174MaskInclusionBlock02
import FleetHelpers.Predecessor174MaskInclusionBlock03
import FleetHelpers.Predecessor174MaskInclusionBlock04
import FleetHelpers.Predecessor174MaskInclusionBlock05
import FleetHelpers.Predecessor174MaskInclusionBlock06
import FleetHelpers.Predecessor174MaskInclusionBlock07
import FleetHelpers.Predecessor174MaskInclusionBlock08
import FleetHelpers.Predecessor174MaskInclusionBlock09
import FleetHelpers.Predecessor174MaskInclusionBlock10
import FleetHelpers.Predecessor174MaskInclusionBlock11
import FleetHelpers.Predecessor174MaskInclusionBlock12
import FleetHelpers.Predecessor174MaskInclusionBlock13
import FleetHelpers.Predecessor174MaskInclusionBlock14
import FleetHelpers.Predecessor174MaskInclusionBlock15
import FleetHelpers.Predecessor174MaskInclusionBlock16
import FleetHelpers.Predecessor174MaskInclusionBlock17
import FleetHelpers.Predecessor174MaskInclusionBlock18
import FleetHelpers.Predecessor174MaskInclusionBlock19

namespace FleetHelpers.Predecessor174MaskInclusion

open FleetHelpers.PairClassificationCohort FleetHelpers.PredecessorRosters12

theorem masks : ThirteenE174Classification.rows.map Parent.mask = all12 := by
  simp only [ThirteenE174Classification.rows,all12,List.map_append,joined00,joined01,joined02,joined03,joined04,joined05,joined06,joined07,joined08,joined09,joined10,joined11,joined12,joined13,joined14,joined15,joined16,joined17,joined18,joined19]

theorem included134 (i b : Nat) (h : r134[i]? = some b) :
    b ∈ ThirteenE174Classification.rows.map Parent.mask := by
  have hpart : b ∈ r134 := List.mem_of_getElem? h
  have hcat : b ∈ all12.take 4881 ++ all12.drop 4881 :=
    List.mem_append.mpr (Or.inl hpart)
  have hb : b ∈ all12 := by simpa only [List.take_append_drop] using hcat
  rw [masks]
  exact hb

theorem included135 (i b : Nat) (h : r135[i]? = some b) :
    b ∈ ThirteenE174Classification.rows.map Parent.mask := by
  have hpart : b ∈ r135 := List.mem_of_getElem? h
  have hcat : b ∈ upper12.take 89 ++ upper12.drop 89 :=
    List.mem_append.mpr (Or.inl hpart)
  have hb : b ∈ upper12 := by simpa only [List.take_append_drop] using hcat
  rw [masks]
  exact upper_in_all hb

theorem included136 (i b : Nat) (h : r136[i]? = some b) :
    b ∈ ThirteenE174Classification.rows.map Parent.mask := by
  have hpart : b ∈ r136 := List.mem_of_getElem? h
  have hcat : b ∈ upper12.take 89 ++ upper12.drop 89 :=
    List.mem_append.mpr (Or.inr hpart)
  have hb : b ∈ upper12 := by simpa only [List.take_append_drop] using hcat
  rw [masks]
  exact upper_in_all hb


end FleetHelpers.Predecessor174MaskInclusion
