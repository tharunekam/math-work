import FleetHelpers.Row8984Face0_00
import FleetHelpers.Row8984Face0_01
import FleetHelpers.Row8984Face0_02
import FleetHelpers.Row8984Face0_03
import FleetHelpers.Row8984Face0_04
import FleetHelpers.Row8984Face0_05
import FleetHelpers.Row8984Face0_06
import FleetHelpers.Row8984Face0_07
import FleetHelpers.Row8984Face0_08
import FleetHelpers.Row8984Face0_09
import FleetHelpers.Row8984Face0_10
import FleetHelpers.Row8984FaceGeometry

namespace FleetHelpers.Row8984.Boundary0
open SixAlcoved
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem at00 : OnFace 0 ⟨1,2,5,4,3⟩ :=
  face_from_generators 0 ⟨1,2,5,4,3⟩ Face0_00.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_00.ok0

private theorem at01 : OnFace 0 ⟨1,3,2,5,4⟩ :=
  face_from_generators 0 ⟨1,3,2,5,4⟩ Face0_03.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_03.ok0

private theorem at02 : OnFace 0 ⟨1,3,5,4,2⟩ :=
  face_from_generators 0 ⟨1,3,5,4,2⟩ Face0_01.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_01.ok0

private theorem at03 : OnFace 0 ⟨1,4,2,5,3⟩ :=
  face_from_generators 0 ⟨1,4,2,5,3⟩ Face0_04.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_04.ok0

private theorem at04 : OnFace 0 ⟨1,4,3,2,5⟩ :=
  face_from_generators 0 ⟨1,4,3,2,5⟩ Face0_08.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_08.ok0

private theorem at05 : OnFace 0 ⟨1,4,3,5,2⟩ :=
  face_from_generators 0 ⟨1,4,3,5,2⟩ Face0_05.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_05.ok0

private theorem at06 : OnFace 0 ⟨1,4,5,3,2⟩ :=
  face_from_generators 0 ⟨1,4,5,3,2⟩ Face0_02.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_02.ok0

private theorem at07 : OnFace 0 ⟨1,5,2,4,3⟩ :=
  face_from_generators 0 ⟨1,5,2,4,3⟩ Face0_06.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_06.ok0

private theorem at08 : OnFace 0 ⟨1,5,3,2,4⟩ :=
  face_from_generators 0 ⟨1,5,3,2,4⟩ Face0_09.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_09.ok0

private theorem at09 : OnFace 0 ⟨1,5,3,4,2⟩ :=
  face_from_generators 0 ⟨1,5,3,4,2⟩ Face0_07.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_07.ok0

private theorem at10 : OnFace 0 ⟨1,5,4,2,3⟩ :=
  face_from_generators 0 ⟨1,5,4,2,3⟩ Face0_10.ray0 ![5, 4, 3, 2, 1, 0] (by decide +kernel) Face0_10.ok0

private theorem at11 : OnFace 0 ⟨2,1,3,5,4⟩ :=
  face_from_generators 0 ⟨2,1,3,5,4⟩ Face0_06.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_06.ok0

private theorem at12 : OnFace 0 ⟨2,1,4,3,5⟩ :=
  face_from_generators 0 ⟨2,1,4,3,5⟩ Face0_09.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_09.ok0

private theorem at13 : OnFace 0 ⟨2,1,4,5,3⟩ :=
  face_from_generators 0 ⟨2,1,4,5,3⟩ Face0_07.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_07.ok0

private theorem at14 : OnFace 0 ⟨2,1,5,3,4⟩ :=
  face_from_generators 0 ⟨2,1,5,3,4⟩ Face0_10.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_10.ok0

private theorem at15 : OnFace 0 ⟨2,3,1,5,4⟩ :=
  face_from_generators 0 ⟨2,3,1,5,4⟩ Face0_00.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_00.ok0

private theorem at16 : OnFace 0 ⟨2,3,5,4,1⟩ :=
  face_from_generators 0 ⟨2,3,5,4,1⟩ Face0_01.ray0 ![5, 5, 3, 2, 1, 0] (by decide +kernel) Face0_01.ok0

private theorem at17 : OnFace 0 ⟨2,4,1,5,3⟩ :=
  face_from_generators 0 ⟨2,4,1,5,3⟩ Face0_01.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_01.ok0

private theorem at18 : OnFace 0 ⟨2,4,3,1,5⟩ :=
  face_from_generators 0 ⟨2,4,3,1,5⟩ Face0_03.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_03.ok0

private theorem at19 : OnFace 0 ⟨2,4,3,5,1⟩ :=
  face_from_generators 0 ⟨2,4,3,5,1⟩ Face0_05.ray0 ![5, 5, 3, 2, 1, 0] (by decide +kernel) Face0_05.ok0

private theorem at20 : OnFace 0 ⟨2,4,5,3,1⟩ :=
  face_from_generators 0 ⟨2,4,5,3,1⟩ Face0_02.ray0 ![5, 5, 3, 2, 1, 0] (by decide +kernel) Face0_02.ok0

private theorem at21 : OnFace 0 ⟨2,5,1,4,3⟩ :=
  face_from_generators 0 ⟨2,5,1,4,3⟩ Face0_02.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_02.ok0

private theorem at22 : OnFace 0 ⟨2,5,3,1,4⟩ :=
  face_from_generators 0 ⟨2,5,3,1,4⟩ Face0_04.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_04.ok0

private theorem at23 : OnFace 0 ⟨2,5,3,4,1⟩ :=
  face_from_generators 0 ⟨2,5,3,4,1⟩ Face0_07.ray0 ![5, 5, 3, 2, 1, 0] (by decide +kernel) Face0_07.ok0

private theorem at24 : OnFace 0 ⟨2,5,4,1,3⟩ :=
  face_from_generators 0 ⟨2,5,4,1,3⟩ Face0_05.ray0 ![5, 5, 4, 3, 2, 1] (by decide +kernel) Face0_05.ok0

private theorem at25 : OnFace 0 ⟨3,1,2,5,4⟩ :=
  face_from_generators 0 ⟨3,1,2,5,4⟩ Face0_02.ray0 ![5, 5, 5, 4, 3, 2] (by decide +kernel) Face0_02.ok0

private theorem at26 : OnFace 0 ⟨3,1,4,2,5⟩ :=
  face_from_generators 0 ⟨3,1,4,2,5⟩ Face0_04.ray0 ![5, 5, 5, 4, 3, 2] (by decide +kernel) Face0_04.ok0

private theorem at27 : OnFace 0 ⟨3,1,4,5,2⟩ :=
  face_from_generators 0 ⟨3,1,4,5,2⟩ Face0_07.ray0 ![5, 5, 5, 3, 2, 1] (by decide +kernel) Face0_07.ok0

private theorem at28 : OnFace 0 ⟨3,1,5,2,4⟩ :=
  face_from_generators 0 ⟨3,1,5,2,4⟩ Face0_05.ray0 ![5, 5, 5, 4, 3, 2] (by decide +kernel) Face0_05.ok0

private theorem at29 : OnFace 0 ⟨3,2,1,4,5⟩ :=
  face_from_generators 0 ⟨3,2,1,4,5⟩ Face0_10.ray0 ![5, 5, 5, 4, 3, 2] (by decide +kernel) Face0_10.ok0

private theorem at30 : OnFace 0 ⟨3,2,4,1,5⟩ :=
  face_from_generators 0 ⟨3,2,4,1,5⟩ Face0_04.ray0 ![5, 5, 5, 4, 3, 2] (by decide +kernel) Face0_04.ok0

private theorem at31 : OnFace 0 ⟨3,2,4,5,1⟩ :=
  face_from_generators 0 ⟨3,2,4,5,1⟩ Face0_07.ray0 ![5, 5, 5, 3, 2, 1] (by decide +kernel) Face0_07.ok0

private theorem at32 : OnFace 0 ⟨3,2,5,1,4⟩ :=
  face_from_generators 0 ⟨3,2,5,1,4⟩ Face0_05.ray0 ![5, 5, 5, 4, 3, 2] (by decide +kernel) Face0_05.ok0

private theorem at33 : OnFace 0 ⟨3,4,1,5,2⟩ :=
  face_from_generators 0 ⟨3,4,1,5,2⟩ Face0_01.ray0 ![5, 5, 5, 3, 2, 1] (by decide +kernel) Face0_01.ok0

private theorem at34 : OnFace 0 ⟨3,4,2,1,5⟩ :=
  face_from_generators 0 ⟨3,4,2,1,5⟩ Face0_00.ray0 ![5, 5, 5, 4, 3, 2] (by decide +kernel) Face0_00.ok0

private theorem at35 : OnFace 0 ⟨3,4,2,5,1⟩ :=
  face_from_generators 0 ⟨3,4,2,5,1⟩ Face0_01.ray0 ![5, 5, 5, 3, 2, 1] (by decide +kernel) Face0_01.ok0

private theorem at36 : OnFace 0 ⟨3,4,5,2,1⟩ :=
  face_from_generators 0 ⟨3,4,5,2,1⟩ Face0_02.ray0 ![5, 5, 5, 2, 1, 0] (by decide +kernel) Face0_02.ok0

private theorem at37 : OnFace 0 ⟨3,5,1,4,2⟩ :=
  face_from_generators 0 ⟨3,5,1,4,2⟩ Face0_02.ray0 ![5, 5, 5, 3, 2, 1] (by decide +kernel) Face0_02.ok0

private theorem at38 : OnFace 0 ⟨3,5,2,1,4⟩ :=
  face_from_generators 0 ⟨3,5,2,1,4⟩ Face0_01.ray0 ![5, 5, 5, 4, 3, 2] (by decide +kernel) Face0_01.ok0

private theorem at39 : OnFace 0 ⟨3,5,2,4,1⟩ :=
  face_from_generators 0 ⟨3,5,2,4,1⟩ Face0_02.ray0 ![5, 5, 5, 3, 2, 1] (by decide +kernel) Face0_02.ok0

private theorem at40 : OnFace 0 ⟨3,5,4,1,2⟩ :=
  face_from_generators 0 ⟨3,5,4,1,2⟩ Face0_05.ray0 ![5, 5, 5, 3, 2, 1] (by decide +kernel) Face0_05.ok0

private theorem at41 : OnFace 0 ⟨4,1,2,5,3⟩ :=
  face_from_generators 0 ⟨4,1,2,5,3⟩ Face0_02.ray0 ![5, 5, 5, 5, 3, 2] (by decide +kernel) Face0_02.ok0

private theorem at42 : OnFace 0 ⟨4,1,3,2,5⟩ :=
  face_from_generators 0 ⟨4,1,3,2,5⟩ Face0_01.ray0 ![5, 5, 5, 5, 4, 3] (by decide +kernel) Face0_01.ok0

private theorem at43 : OnFace 0 ⟨4,1,3,5,2⟩ :=
  face_from_generators 0 ⟨4,1,3,5,2⟩ Face0_02.ray0 ![5, 5, 5, 5, 3, 2] (by decide +kernel) Face0_02.ok0

private theorem at44 : OnFace 0 ⟨4,1,5,2,3⟩ :=
  face_from_generators 0 ⟨4,1,5,2,3⟩ Face0_05.ray0 ![5, 5, 5, 5, 3, 2] (by decide +kernel) Face0_05.ok0

private theorem at45 : OnFace 0 ⟨4,2,1,3,5⟩ :=
  face_from_generators 0 ⟨4,2,1,3,5⟩ Face0_05.ray0 ![5, 5, 5, 5, 4, 3] (by decide +kernel) Face0_05.ok0

private theorem at46 : OnFace 0 ⟨4,2,3,1,5⟩ :=
  face_from_generators 0 ⟨4,2,3,1,5⟩ Face0_01.ray0 ![5, 5, 5, 5, 4, 3] (by decide +kernel) Face0_01.ok0

private theorem at47 : OnFace 0 ⟨4,2,3,5,1⟩ :=
  face_from_generators 0 ⟨4,2,3,5,1⟩ Face0_02.ray0 ![5, 5, 5, 5, 3, 2] (by decide +kernel) Face0_02.ok0

private theorem at48 : OnFace 0 ⟨4,2,5,1,3⟩ :=
  face_from_generators 0 ⟨4,2,5,1,3⟩ Face0_05.ray0 ![5, 5, 5, 5, 3, 2] (by decide +kernel) Face0_05.ok0

private theorem at49 : OnFace 0 ⟨4,3,1,2,5⟩ :=
  face_from_generators 0 ⟨4,3,1,2,5⟩ Face0_05.ray0 ![5, 5, 5, 5, 4, 3] (by decide +kernel) Face0_05.ok0

private theorem at50 : OnFace 0 ⟨4,3,5,1,2⟩ :=
  face_from_generators 0 ⟨4,3,5,1,2⟩ Face0_05.ray0 ![5, 5, 5, 5, 3, 2] (by decide +kernel) Face0_05.ok0

private theorem at51 : OnFace 0 ⟨4,5,1,3,2⟩ :=
  face_from_generators 0 ⟨4,5,1,3,2⟩ Face0_02.ray0 ![5, 5, 5, 5, 2, 1] (by decide +kernel) Face0_02.ok0

private theorem at52 : OnFace 0 ⟨4,5,2,1,3⟩ :=
  face_from_generators 0 ⟨4,5,2,1,3⟩ Face0_01.ray0 ![5, 5, 5, 5, 3, 2] (by decide +kernel) Face0_01.ok0

private theorem at53 : OnFace 0 ⟨4,5,2,3,1⟩ :=
  face_from_generators 0 ⟨4,5,2,3,1⟩ Face0_02.ray0 ![5, 5, 5, 5, 2, 1] (by decide +kernel) Face0_02.ok0

private theorem at54 : OnFace 0 ⟨4,5,3,1,2⟩ :=
  face_from_generators 0 ⟨4,5,3,1,2⟩ Face0_01.ray0 ![5, 5, 5, 5, 3, 2] (by decide +kernel) Face0_01.ok0

private theorem at55 : OnFace 0 ⟨5,1,2,4,3⟩ :=
  face_from_generators 0 ⟨5,1,2,4,3⟩ Face0_02.ray0 ![5, 5, 5, 5, 5, 2] (by decide +kernel) Face0_02.ok0

private theorem at56 : OnFace 0 ⟨5,1,3,2,4⟩ :=
  face_from_generators 0 ⟨5,1,3,2,4⟩ Face0_01.ray0 ![5, 5, 5, 5, 5, 3] (by decide +kernel) Face0_01.ok0

private theorem at57 : OnFace 0 ⟨5,1,3,4,2⟩ :=
  face_from_generators 0 ⟨5,1,3,4,2⟩ Face0_02.ray0 ![5, 5, 5, 5, 5, 2] (by decide +kernel) Face0_02.ok0

private theorem at58 : OnFace 0 ⟨5,1,4,2,3⟩ :=
  face_from_generators 0 ⟨5,1,4,2,3⟩ Face0_01.ray0 ![5, 5, 5, 5, 5, 3] (by decide +kernel) Face0_01.ok0

private theorem at59 : OnFace 0 ⟨5,2,1,3,4⟩ :=
  face_from_generators 0 ⟨5,2,1,3,4⟩ Face0_05.ray0 ![5, 5, 5, 5, 5, 3] (by decide +kernel) Face0_05.ok0

private theorem at60 : OnFace 0 ⟨5,2,3,1,4⟩ :=
  face_from_generators 0 ⟨5,2,3,1,4⟩ Face0_01.ray0 ![5, 5, 5, 5, 5, 3] (by decide +kernel) Face0_01.ok0

private theorem at61 : OnFace 0 ⟨5,2,3,4,1⟩ :=
  face_from_generators 0 ⟨5,2,3,4,1⟩ Face0_02.ray0 ![5, 5, 5, 5, 5, 2] (by decide +kernel) Face0_02.ok0

private theorem at62 : OnFace 0 ⟨5,2,4,1,3⟩ :=
  face_from_generators 0 ⟨5,2,4,1,3⟩ Face0_01.ray0 ![5, 5, 5, 5, 5, 3] (by decide +kernel) Face0_01.ok0

private theorem at63 : OnFace 0 ⟨5,3,1,2,4⟩ :=
  face_from_generators 0 ⟨5,3,1,2,4⟩ Face0_05.ray0 ![5, 5, 5, 5, 5, 3] (by decide +kernel) Face0_05.ok0

private theorem at64 : OnFace 0 ⟨5,3,4,1,2⟩ :=
  face_from_generators 0 ⟨5,3,4,1,2⟩ Face0_01.ray0 ![5, 5, 5, 5, 5, 3] (by decide +kernel) Face0_01.ok0

private theorem at65 : OnFace 0 ⟨5,4,1,2,3⟩ :=
  face_from_generators 0 ⟨5,4,1,2,3⟩ Face0_05.ray0 ![5, 5, 5, 5, 5, 3] (by decide +kernel) Face0_05.ok0

theorem all_faces : ∀ p ∈ catalog, OnFace 0 p := by
  simp only [catalog,List.forall_mem_cons]
  exact ⟨at00,at01,at02,at03,at04,at05,at06,at07,at08,at09,at10,at11,at12,at13,at14,at15,at16,at17,at18,at19,at20,at21,at22,at23,at24,at25,at26,at27,at28,at29,at30,at31,at32,at33,at34,at35,at36,at37,at38,at39,at40,at41,at42,at43,at44,at45,at46,at47,at48,at49,at50,at51,at52,at53,at54,at55,at56,at57,at58,at59,at60,at61,at62,at63,at64,at65,fun _ h => by cases h⟩
end FleetHelpers.Row8984.Boundary0
