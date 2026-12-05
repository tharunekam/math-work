import FleetHelpers.Row8984Face5_00
import FleetHelpers.Row8984Face5_01
import FleetHelpers.Row8984Face5_02
import FleetHelpers.Row8984Face5_03
import FleetHelpers.Row8984Face5_04
import FleetHelpers.Row8984Face5_05
import FleetHelpers.Row8984Face5_06
import FleetHelpers.Row8984Face5_07
import FleetHelpers.Row8984Face5_08
import FleetHelpers.Row8984Face5_09
import FleetHelpers.Row8984Face5_10
import FleetHelpers.Row8984FaceGeometry

namespace FleetHelpers.Row8984.Boundary5
open SixAlcoved
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem at00 : OnFace 5 ⟨1,2,5,4,3⟩ :=
  face_from_generators 5 ⟨1,2,5,4,3⟩ Face5_02.ray0 ![2, 1, 0, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at01 : OnFace 5 ⟨1,3,2,5,4⟩ :=
  face_from_generators 5 ⟨1,3,2,5,4⟩ Face5_01.ray0 ![3, 2, 1, 0, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at02 : OnFace 5 ⟨1,3,5,4,2⟩ :=
  face_from_generators 5 ⟨1,3,5,4,2⟩ Face5_02.ray0 ![2, 1, 5, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at03 : OnFace 5 ⟨1,4,2,5,3⟩ :=
  face_from_generators 5 ⟨1,4,2,5,3⟩ Face5_01.ray0 ![3, 2, 1, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at04 : OnFace 5 ⟨1,4,3,2,5⟩ :=
  face_from_generators 5 ⟨1,4,3,2,5⟩ Face5_00.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_00.ok0

private theorem at05 : OnFace 5 ⟨1,4,3,5,2⟩ :=
  face_from_generators 5 ⟨1,4,3,5,2⟩ Face5_01.ray0 ![3, 2, 5, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at06 : OnFace 5 ⟨1,4,5,3,2⟩ :=
  face_from_generators 5 ⟨1,4,5,3,2⟩ Face5_02.ray0 ![2, 1, 5, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at07 : OnFace 5 ⟨1,5,2,4,3⟩ :=
  face_from_generators 5 ⟨1,5,2,4,3⟩ Face5_01.ray0 ![3, 2, 1, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at08 : OnFace 5 ⟨1,5,3,2,4⟩ :=
  face_from_generators 5 ⟨1,5,3,2,4⟩ Face5_00.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_00.ok0

private theorem at09 : OnFace 5 ⟨1,5,3,4,2⟩ :=
  face_from_generators 5 ⟨1,5,3,4,2⟩ Face5_01.ray0 ![3, 2, 5, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at10 : OnFace 5 ⟨1,5,4,2,3⟩ :=
  face_from_generators 5 ⟨1,5,4,2,3⟩ Face5_00.ray0 ![4, 3, 2, 5, 5, 5] (by decide +kernel) Face5_00.ok0

private theorem at11 : OnFace 5 ⟨2,1,3,5,4⟩ :=
  face_from_generators 5 ⟨2,1,3,5,4⟩ Face5_05.ray0 ![3, 2, 1, 0, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at12 : OnFace 5 ⟨2,1,4,3,5⟩ :=
  face_from_generators 5 ⟨2,1,4,3,5⟩ Face5_03.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_03.ok0

private theorem at13 : OnFace 5 ⟨2,1,4,5,3⟩ :=
  face_from_generators 5 ⟨2,1,4,5,3⟩ Face5_05.ray0 ![3, 2, 1, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at14 : OnFace 5 ⟨2,1,5,3,4⟩ :=
  face_from_generators 5 ⟨2,1,5,3,4⟩ Face5_03.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_03.ok0

private theorem at15 : OnFace 5 ⟨2,3,1,5,4⟩ :=
  face_from_generators 5 ⟨2,3,1,5,4⟩ Face5_02.ray0 ![3, 2, 1, 0, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at16 : OnFace 5 ⟨2,3,5,4,1⟩ :=
  face_from_generators 5 ⟨2,3,5,4,1⟩ Face5_02.ray0 ![2, 5, 5, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at17 : OnFace 5 ⟨2,4,1,5,3⟩ :=
  face_from_generators 5 ⟨2,4,1,5,3⟩ Face5_02.ray0 ![3, 2, 1, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at18 : OnFace 5 ⟨2,4,3,1,5⟩ :=
  face_from_generators 5 ⟨2,4,3,1,5⟩ Face5_01.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_01.ok0

private theorem at19 : OnFace 5 ⟨2,4,3,5,1⟩ :=
  face_from_generators 5 ⟨2,4,3,5,1⟩ Face5_01.ray0 ![3, 5, 5, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at20 : OnFace 5 ⟨2,4,5,3,1⟩ :=
  face_from_generators 5 ⟨2,4,5,3,1⟩ Face5_02.ray0 ![2, 5, 5, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at21 : OnFace 5 ⟨2,5,1,4,3⟩ :=
  face_from_generators 5 ⟨2,5,1,4,3⟩ Face5_02.ray0 ![3, 2, 1, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at22 : OnFace 5 ⟨2,5,3,1,4⟩ :=
  face_from_generators 5 ⟨2,5,3,1,4⟩ Face5_01.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at23 : OnFace 5 ⟨2,5,3,4,1⟩ :=
  face_from_generators 5 ⟨2,5,3,4,1⟩ Face5_01.ray0 ![3, 5, 5, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at24 : OnFace 5 ⟨2,5,4,1,3⟩ :=
  face_from_generators 5 ⟨2,5,4,1,3⟩ Face5_01.ray0 ![4, 3, 2, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at25 : OnFace 5 ⟨3,1,2,5,4⟩ :=
  face_from_generators 5 ⟨3,1,2,5,4⟩ Face5_07.ray0 ![3, 2, 1, 0, 5, 5] (by decide +kernel) Face5_07.ok0

private theorem at26 : OnFace 5 ⟨3,1,4,2,5⟩ :=
  face_from_generators 5 ⟨3,1,4,2,5⟩ Face5_04.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_04.ok0

private theorem at27 : OnFace 5 ⟨3,1,4,5,2⟩ :=
  face_from_generators 5 ⟨3,1,4,5,2⟩ Face5_05.ray0 ![3, 2, 5, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at28 : OnFace 5 ⟨3,1,5,2,4⟩ :=
  face_from_generators 5 ⟨3,1,5,2,4⟩ Face5_04.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_04.ok0

private theorem at29 : OnFace 5 ⟨3,2,1,4,5⟩ :=
  face_from_generators 5 ⟨3,2,1,4,5⟩ Face5_08.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_08.ok0

private theorem at30 : OnFace 5 ⟨3,2,4,1,5⟩ :=
  face_from_generators 5 ⟨3,2,4,1,5⟩ Face5_05.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_05.ok0

private theorem at31 : OnFace 5 ⟨3,2,4,5,1⟩ :=
  face_from_generators 5 ⟨3,2,4,5,1⟩ Face5_05.ray0 ![3, 5, 5, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at32 : OnFace 5 ⟨3,2,5,1,4⟩ :=
  face_from_generators 5 ⟨3,2,5,1,4⟩ Face5_05.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at33 : OnFace 5 ⟨3,4,1,5,2⟩ :=
  face_from_generators 5 ⟨3,4,1,5,2⟩ Face5_02.ray0 ![3, 2, 5, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at34 : OnFace 5 ⟨3,4,2,1,5⟩ :=
  face_from_generators 5 ⟨3,4,2,1,5⟩ Face5_02.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_02.ok0

private theorem at35 : OnFace 5 ⟨3,4,2,5,1⟩ :=
  face_from_generators 5 ⟨3,4,2,5,1⟩ Face5_01.ray0 ![3, 5, 5, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at36 : OnFace 5 ⟨3,4,5,2,1⟩ :=
  face_from_generators 5 ⟨3,4,5,2,1⟩ Face5_02.ray0 ![2, 5, 5, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at37 : OnFace 5 ⟨3,5,1,4,2⟩ :=
  face_from_generators 5 ⟨3,5,1,4,2⟩ Face5_02.ray0 ![3, 2, 5, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at38 : OnFace 5 ⟨3,5,2,1,4⟩ :=
  face_from_generators 5 ⟨3,5,2,1,4⟩ Face5_02.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at39 : OnFace 5 ⟨3,5,2,4,1⟩ :=
  face_from_generators 5 ⟨3,5,2,4,1⟩ Face5_01.ray0 ![3, 5, 5, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at40 : OnFace 5 ⟨3,5,4,1,2⟩ :=
  face_from_generators 5 ⟨3,5,4,1,2⟩ Face5_01.ray0 ![4, 3, 5, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at41 : OnFace 5 ⟨4,1,2,5,3⟩ :=
  face_from_generators 5 ⟨4,1,2,5,3⟩ Face5_07.ray0 ![3, 2, 1, 5, 5, 5] (by decide +kernel) Face5_07.ok0

private theorem at42 : OnFace 5 ⟨4,1,3,2,5⟩ :=
  face_from_generators 5 ⟨4,1,3,2,5⟩ Face5_06.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_06.ok0

private theorem at43 : OnFace 5 ⟨4,1,3,5,2⟩ :=
  face_from_generators 5 ⟨4,1,3,5,2⟩ Face5_05.ray0 ![3, 2, 5, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at44 : OnFace 5 ⟨4,1,5,2,3⟩ :=
  face_from_generators 5 ⟨4,1,5,2,3⟩ Face5_04.ray0 ![4, 3, 2, 5, 5, 5] (by decide +kernel) Face5_04.ok0

private theorem at45 : OnFace 5 ⟨4,2,1,3,5⟩ :=
  face_from_generators 5 ⟨4,2,1,3,5⟩ Face5_09.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_09.ok0

private theorem at46 : OnFace 5 ⟨4,2,3,1,5⟩ :=
  face_from_generators 5 ⟨4,2,3,1,5⟩ Face5_07.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_07.ok0

private theorem at47 : OnFace 5 ⟨4,2,3,5,1⟩ :=
  face_from_generators 5 ⟨4,2,3,5,1⟩ Face5_05.ray0 ![3, 5, 5, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at48 : OnFace 5 ⟨4,2,5,1,3⟩ :=
  face_from_generators 5 ⟨4,2,5,1,3⟩ Face5_05.ray0 ![4, 3, 2, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at49 : OnFace 5 ⟨4,3,1,2,5⟩ :=
  face_from_generators 5 ⟨4,3,1,2,5⟩ Face5_10.ray0 ![4, 3, 2, 1, 0, 5] (by decide +kernel) Face5_10.ok0

private theorem at50 : OnFace 5 ⟨4,3,5,1,2⟩ :=
  face_from_generators 5 ⟨4,3,5,1,2⟩ Face5_05.ray0 ![4, 3, 5, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at51 : OnFace 5 ⟨4,5,1,3,2⟩ :=
  face_from_generators 5 ⟨4,5,1,3,2⟩ Face5_02.ray0 ![3, 2, 5, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at52 : OnFace 5 ⟨4,5,2,1,3⟩ :=
  face_from_generators 5 ⟨4,5,2,1,3⟩ Face5_02.ray0 ![4, 3, 2, 5, 5, 5] (by decide +kernel) Face5_02.ok0

private theorem at53 : OnFace 5 ⟨4,5,2,3,1⟩ :=
  face_from_generators 5 ⟨4,5,2,3,1⟩ Face5_01.ray0 ![3, 5, 5, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at54 : OnFace 5 ⟨4,5,3,1,2⟩ :=
  face_from_generators 5 ⟨4,5,3,1,2⟩ Face5_01.ray0 ![4, 3, 5, 5, 5, 5] (by decide +kernel) Face5_01.ok0

private theorem at55 : OnFace 5 ⟨5,1,2,4,3⟩ :=
  face_from_generators 5 ⟨5,1,2,4,3⟩ Face5_07.ray0 ![3, 2, 1, 5, 5, 5] (by decide +kernel) Face5_07.ok0

private theorem at56 : OnFace 5 ⟨5,1,3,2,4⟩ :=
  face_from_generators 5 ⟨5,1,3,2,4⟩ Face5_06.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_06.ok0

private theorem at57 : OnFace 5 ⟨5,1,3,4,2⟩ :=
  face_from_generators 5 ⟨5,1,3,4,2⟩ Face5_05.ray0 ![3, 2, 5, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at58 : OnFace 5 ⟨5,1,4,2,3⟩ :=
  face_from_generators 5 ⟨5,1,4,2,3⟩ Face5_04.ray0 ![4, 3, 2, 5, 5, 5] (by decide +kernel) Face5_04.ok0

private theorem at59 : OnFace 5 ⟨5,2,1,3,4⟩ :=
  face_from_generators 5 ⟨5,2,1,3,4⟩ Face5_09.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_09.ok0

private theorem at60 : OnFace 5 ⟨5,2,3,1,4⟩ :=
  face_from_generators 5 ⟨5,2,3,1,4⟩ Face5_07.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_07.ok0

private theorem at61 : OnFace 5 ⟨5,2,3,4,1⟩ :=
  face_from_generators 5 ⟨5,2,3,4,1⟩ Face5_05.ray0 ![3, 5, 5, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at62 : OnFace 5 ⟨5,2,4,1,3⟩ :=
  face_from_generators 5 ⟨5,2,4,1,3⟩ Face5_05.ray0 ![4, 3, 2, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at63 : OnFace 5 ⟨5,3,1,2,4⟩ :=
  face_from_generators 5 ⟨5,3,1,2,4⟩ Face5_10.ray0 ![4, 3, 2, 1, 5, 5] (by decide +kernel) Face5_10.ok0

private theorem at64 : OnFace 5 ⟨5,3,4,1,2⟩ :=
  face_from_generators 5 ⟨5,3,4,1,2⟩ Face5_05.ray0 ![4, 3, 5, 5, 5, 5] (by decide +kernel) Face5_05.ok0

private theorem at65 : OnFace 5 ⟨5,4,1,2,3⟩ :=
  face_from_generators 5 ⟨5,4,1,2,3⟩ Face5_10.ray0 ![4, 3, 2, 5, 5, 5] (by decide +kernel) Face5_10.ok0

theorem all_faces : ∀ p ∈ catalog, OnFace 5 p := by
  simp only [catalog,List.forall_mem_cons]
  exact ⟨at00,at01,at02,at03,at04,at05,at06,at07,at08,at09,at10,at11,at12,at13,at14,at15,at16,at17,at18,at19,at20,at21,at22,at23,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at34,at35,at36,at37,at38,at39,at40,at41,at42,at43,at44,at45,at46,at47,at48,at49,at50,at51,at52,at53,at54,at55,at56,at57,at58,at59,at60,at61,at62,at63,at64,at65,fun _ h => by cases h⟩
end FleetHelpers.Row8984.Boundary5
