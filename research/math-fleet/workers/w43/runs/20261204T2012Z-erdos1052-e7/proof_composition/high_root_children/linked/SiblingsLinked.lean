import InitialLinked
import SevenAfterFiveData
import ElevenSiblingsData
import P17C0
import P19C0
import P13C36
import P13C37
import P13C18
import P13C38
import P13C55
import P13C56
import P13C75
import P13C76
import P13C77
import P13C78
import P13C57
import P13C81
import P13C82
import P13C83
import P13C84
import P13C85
import P13C89
import P13C90
import P13C127
import P13C128
import P13C137
import P13C140
import P13C109
import P13C141
import P13C144
import P13C146
import P13C165
import P13C166
import P13C167
import P13C147
import P13C168
import P13C169
import P13C170
import P13C177
import P13C179
import P13C181
import P13C189
import P13C190
import P13C191
import P13C192
import P13C193
import P13C194
import P13C197
import P13C198
import P13C91
import P13C199
import P13C205
import P13C206
import P13C237
import P13C239
import P13C240
import P13C243
import P13C219
import P13C244
import P13C255
import P13C264
import P13C267
import P13C268
import P13C273
import P13C275
import P13C279
import P13C280
import P13C300
import P13C302
import P13C303
import P13C305
import P13C306
import P13C315
import P13C319
import P13C320
import P13C322
import P13C323
import P13C327
import P13C328
import P13C330
import P13C282
import P13C331
import P13C338
import P13C339
import P13C340
import P13C341
import P13C342
import P13C344
import P13C350
import P13C352
import P13C356
import P13C358
import P13C372
import P13C375
import P13C377
import P13C381
import P13C383
import P13C386
import P13C387
import P13C389
import P13C401
import P13C0

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace SevenHigh.RealSiblings.P17C0
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [17, 7, 5, 23, 137, 547] [3] 18 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [17, 7, 5, 23, 137, 547] 18 tree5 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P17C0
#print axioms SevenHigh.RealSiblings.P17C0.excluded

namespace SevenHigh.RealSiblings.P19C0
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [19, 7, 5, 23, 137, 547] [3] 20 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [19, 7, 5, 23, 137, 547] 20 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P19C0
#print axioms SevenHigh.RealSiblings.P19C0.excluded

namespace SevenHigh.RealSiblings.P13C36
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2478403, 2178271, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2478404 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [2478403, 2178271, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2478404 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C36
#print axioms SevenHigh.RealSiblings.P13C36.excluded

namespace SevenHigh.RealSiblings.P13C37
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2478403, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2478404 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [2478403, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2478404 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C37
#print axioms SevenHigh.RealSiblings.P13C37.excluded

namespace SevenHigh.RealSiblings.P13C18
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 499424 → False := by
  refine SevenHighStrong.sharpSound C [([2478403, 2178271, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2478404), ([2478403, 499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2478404)] ?_ 64 [499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 499424 tree17 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h36 | h37
  · rcases h36 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C36.excluded C hs
  · rcases h37 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C37.excluded C hs

end SevenHigh.RealSiblings.P13C18
#print axioms SevenHigh.RealSiblings.P13C18.excluded

namespace SevenHigh.RealSiblings.P13C38
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [524287, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree13 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C38
#print axioms SevenHigh.RealSiblings.P13C38.excluded

namespace SevenHigh.RealSiblings.P13C55
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [770047, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 770048 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [770047, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 770048 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C55
#print axioms SevenHigh.RealSiblings.P13C55.excluded

namespace SevenHigh.RealSiblings.P13C56
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C56
#print axioms SevenHigh.RealSiblings.P13C56.excluded

namespace SevenHigh.RealSiblings.P13C75
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1251961, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1251962 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1251961, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1251962 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C75
#print axioms SevenHigh.RealSiblings.P13C75.excluded

namespace SevenHigh.RealSiblings.P13C76
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1599691, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1599692 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1599691, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1599692 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C76
#print axioms SevenHigh.RealSiblings.P13C76.excluded

namespace SevenHigh.RealSiblings.P13C77
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1251961, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1251962 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1251961, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1251962 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C77
#print axioms SevenHigh.RealSiblings.P13C77.excluded

namespace SevenHigh.RealSiblings.P13C78
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [524287, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C78
#print axioms SevenHigh.RealSiblings.P13C78.excluded

namespace SevenHigh.RealSiblings.P13C57
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 131072 → False := by
  refine SevenHighStrong.sharpSound C [([1251961, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1251962), ([1599691, 1048573, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1599692), ([1251961, 524287, 499423, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1251962), ([524287, 131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288)] ?_ 64 [131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 131072 tree12 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h75 | h76 | h77 | h78
  · rcases h75 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C75.excluded C hs
  · rcases h76 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C76.excluded C hs
  · rcases h77 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C77.excluded C hs
  · rcases h78 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C78.excluded C hs

end SevenHigh.RealSiblings.P13C57
#print axioms SevenHigh.RealSiblings.P13C57.excluded

namespace SevenHigh.RealSiblings.P13C81
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [272287, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 272288 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [272287, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 272288 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C81
#print axioms SevenHigh.RealSiblings.P13C81.excluded

namespace SevenHigh.RealSiblings.P13C82
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C82
#print axioms SevenHigh.RealSiblings.P13C82.excluded

namespace SevenHigh.RealSiblings.P13C83
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C83
#print axioms SevenHigh.RealSiblings.P13C83.excluded

namespace SevenHigh.RealSiblings.P13C84
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [68071, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 68072 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [68071, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68072 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C84
#print axioms SevenHigh.RealSiblings.P13C84.excluded

namespace SevenHigh.RealSiblings.P13C85
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C85
#print axioms SevenHigh.RealSiblings.P13C85.excluded

namespace SevenHigh.RealSiblings.P13C89
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C89
#print axioms SevenHigh.RealSiblings.P13C89.excluded

namespace SevenHigh.RealSiblings.P13C90
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C90
#print axioms SevenHigh.RealSiblings.P13C90.excluded

namespace SevenHigh.RealSiblings.P13C127
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [3079627, 1674271, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 3079628 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [3079627, 1674271, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 3079628 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C127
#print axioms SevenHigh.RealSiblings.P13C127.excluded

namespace SevenHigh.RealSiblings.P13C128
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree8 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C128
#print axioms SevenHigh.RealSiblings.P13C128.excluded

namespace SevenHigh.RealSiblings.P13C137
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2195383, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2195384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [2195383, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2195384 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C137
#print axioms SevenHigh.RealSiblings.P13C137.excluded

namespace SevenHigh.RealSiblings.P13C140
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [3079627, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 3079628 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [3079627, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 3079628 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C140
#print axioms SevenHigh.RealSiblings.P13C140.excluded

namespace SevenHigh.RealSiblings.P13C109
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [([3079627, 1674271, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 3079628), ([1756483, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([2195383, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2195384), ([3079627, 524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 3079628)] ?_ 64 [524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree16 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h127 | h128 | h137 | h140
  · rcases h127 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C127.excluded C hs
  · rcases h128 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C128.excluded C hs
  · rcases h137 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C137.excluded C hs
  · rcases h140 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C140.excluded C hs

end SevenHigh.RealSiblings.P13C109
#print axioms SevenHigh.RealSiblings.P13C109.excluded

namespace SevenHigh.RealSiblings.P13C141
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [770047, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 770048 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [770047, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 770048 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C141
#print axioms SevenHigh.RealSiblings.P13C141.excluded

namespace SevenHigh.RealSiblings.P13C144
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1674271, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1674272 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1674271, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1674272 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C144
#print axioms SevenHigh.RealSiblings.P13C144.excluded

namespace SevenHigh.RealSiblings.P13C146
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C146
#print axioms SevenHigh.RealSiblings.P13C146.excluded

namespace SevenHigh.RealSiblings.P13C165
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C165
#print axioms SevenHigh.RealSiblings.P13C165.excluded

namespace SevenHigh.RealSiblings.P13C166
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2195383, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2195384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [2195383, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2195384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C166
#print axioms SevenHigh.RealSiblings.P13C166.excluded

namespace SevenHigh.RealSiblings.P13C167
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1756483, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1756484 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1756483, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1756484 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C167
#print axioms SevenHigh.RealSiblings.P13C167.excluded

namespace SevenHigh.RealSiblings.P13C147
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [([1756483, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([2195383, 1674271, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2195384), ([1756483, 524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484)] ?_ 64 [524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree14 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h165 | h166 | h167
  · rcases h165 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C165.excluded C hs
  · rcases h166 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C166.excluded C hs
  · rcases h167 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C167.excluded C hs

end SevenHigh.RealSiblings.P13C147
#print axioms SevenHigh.RealSiblings.P13C147.excluded

namespace SevenHigh.RealSiblings.P13C168
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [770047, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 770048 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [770047, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 770048 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C168
#print axioms SevenHigh.RealSiblings.P13C168.excluded

namespace SevenHigh.RealSiblings.P13C169
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [1674271, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 1674272 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [1674271, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 1674272 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C169
#print axioms SevenHigh.RealSiblings.P13C169.excluded

namespace SevenHigh.RealSiblings.P13C170
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [499423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 499424 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [499423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 499424 tree6 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C170
#print axioms SevenHigh.RealSiblings.P13C170.excluded

namespace SevenHigh.RealSiblings.P13C177
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [524287, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 524288 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [524287, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 524288 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C177
#print axioms SevenHigh.RealSiblings.P13C177.excluded

namespace SevenHigh.RealSiblings.P13C179
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [131071, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 131072 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [131071, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 131072 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C179
#print axioms SevenHigh.RealSiblings.P13C179.excluded

namespace SevenHigh.RealSiblings.P13C181
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree7 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C181
#print axioms SevenHigh.RealSiblings.P13C181.excluded

namespace SevenHigh.RealSiblings.P13C189
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [52321, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 52322 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [52321, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 52322 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C189
#print axioms SevenHigh.RealSiblings.P13C189.excluded

namespace SevenHigh.RealSiblings.P13C190
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C190
#print axioms SevenHigh.RealSiblings.P13C190.excluded

namespace SevenHigh.RealSiblings.P13C191
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C191
#print axioms SevenHigh.RealSiblings.P13C191.excluded

namespace SevenHigh.RealSiblings.P13C192
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [55207, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 55208 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [55207, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 55208 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C192
#print axioms SevenHigh.RealSiblings.P13C192.excluded

namespace SevenHigh.RealSiblings.P13C193
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [68071, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 68072 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [68071, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68072 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C193
#print axioms SevenHigh.RealSiblings.P13C193.excluded

namespace SevenHigh.RealSiblings.P13C194
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [26161, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 26162 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [26161, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 26162 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C194
#print axioms SevenHigh.RealSiblings.P13C194.excluded

namespace SevenHigh.RealSiblings.P13C197
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C197
#print axioms SevenHigh.RealSiblings.P13C197.excluded

namespace SevenHigh.RealSiblings.P13C198
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [50383, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 50384 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [50383, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 50384 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C198
#print axioms SevenHigh.RealSiblings.P13C198.excluded

namespace SevenHigh.RealSiblings.P13C91
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 15608 → False := by
  refine SevenHighStrong.sharpSound C [([524287, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([770047, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 770048), ([1674271, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1674272), ([1756483, 499423, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([524287, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([770047, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 770048), ([1674271, 274423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1674272), ([499423, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 499424), ([524287, 52321, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([131071, 34303, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 131072), ([50383, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([52321, 26161, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 52322), ([34303, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([55207, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 55208), ([68071, 16381, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68072), ([26161, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 26162), ([34303, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384)] ?_ 64 [15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15608 tree17 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h109 | h141 | h144 | h146 | h147 | h168 | h169 | h170 | h177 | h179 | h181 | h189 | h190 | h191 | h192 | h193 | h194 | h197 | h198
  · rcases h109 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C109.excluded C hs
  · rcases h141 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C141.excluded C hs
  · rcases h144 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C144.excluded C hs
  · rcases h146 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C146.excluded C hs
  · rcases h147 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C147.excluded C hs
  · rcases h168 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C168.excluded C hs
  · rcases h169 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C169.excluded C hs
  · rcases h170 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C170.excluded C hs
  · rcases h177 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C177.excluded C hs
  · rcases h179 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C179.excluded C hs
  · rcases h181 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C181.excluded C hs
  · rcases h189 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C189.excluded C hs
  · rcases h190 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C190.excluded C hs
  · rcases h191 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C191.excluded C hs
  · rcases h192 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C192.excluded C hs
  · rcases h193 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C193.excluded C hs
  · rcases h194 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C194.excluded C hs
  · rcases h197 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C197.excluded C hs
  · rcases h198 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C198.excluded C hs

end SevenHigh.RealSiblings.P13C91
#print axioms SevenHigh.RealSiblings.P13C91.excluded

namespace SevenHigh.RealSiblings.P13C199
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C199
#print axioms SevenHigh.RealSiblings.P13C199.excluded

namespace SevenHigh.RealSiblings.P13C205
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [26161, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 26162 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [26161, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 26162 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C205
#print axioms SevenHigh.RealSiblings.P13C205.excluded

namespace SevenHigh.RealSiblings.P13C206
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9781, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9782 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9781, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9782 tree11 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C206
#print axioms SevenHigh.RealSiblings.P13C206.excluded

namespace SevenHigh.RealSiblings.P13C237
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C237
#print axioms SevenHigh.RealSiblings.P13C237.excluded

namespace SevenHigh.RealSiblings.P13C239
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [34303, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 34304 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [34303, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 34304 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C239
#print axioms SevenHigh.RealSiblings.P13C239.excluded

namespace SevenHigh.RealSiblings.P13C240
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C240
#print axioms SevenHigh.RealSiblings.P13C240.excluded

namespace SevenHigh.RealSiblings.P13C243
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C243
#print axioms SevenHigh.RealSiblings.P13C243.excluded

namespace SevenHigh.RealSiblings.P13C219
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13184 → False := by
  refine SevenHighStrong.sharpSound C [([18541, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([34303, 15607, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([16381, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542)] ?_ 64 [13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree14 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h237 | h239 | h240 | h243
  · rcases h237 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C237.excluded C hs
  · rcases h239 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C239.excluded C hs
  · rcases h240 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C240.excluded C hs
  · rcases h243 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C243.excluded C hs

end SevenHigh.RealSiblings.P13C219
#print axioms SevenHigh.RealSiblings.P13C219.excluded

namespace SevenHigh.RealSiblings.P13C244
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13723, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13724 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13723, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree9 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C244
#print axioms SevenHigh.RealSiblings.P13C244.excluded

namespace SevenHigh.RealSiblings.P13C255
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [15607, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 15608 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [15607, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15608 tree6 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C255
#print axioms SevenHigh.RealSiblings.P13C255.excluded

namespace SevenHigh.RealSiblings.P13C264
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C264
#print axioms SevenHigh.RealSiblings.P13C264.excluded

namespace SevenHigh.RealSiblings.P13C267
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C267
#print axioms SevenHigh.RealSiblings.P13C267.excluded

namespace SevenHigh.RealSiblings.P13C268
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9343, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9344 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9343, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9344 tree4 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C268
#print axioms SevenHigh.RealSiblings.P13C268.excluded

namespace SevenHigh.RealSiblings.P13C273
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9781, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9782 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9781, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9782 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C273
#print axioms SevenHigh.RealSiblings.P13C273.excluded

namespace SevenHigh.RealSiblings.P13C275
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13183, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13184 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13183, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C275
#print axioms SevenHigh.RealSiblings.P13C275.excluded

namespace SevenHigh.RealSiblings.P13C279
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13723, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13724 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13723, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C279
#print axioms SevenHigh.RealSiblings.P13C279.excluded

namespace SevenHigh.RealSiblings.P13C280
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [15607, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 15608 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [15607, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15608 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C280
#print axioms SevenHigh.RealSiblings.P13C280.excluded

namespace SevenHigh.RealSiblings.P13C300
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C300
#print axioms SevenHigh.RealSiblings.P13C300.excluded

namespace SevenHigh.RealSiblings.P13C302
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C302
#print axioms SevenHigh.RealSiblings.P13C302.excluded

namespace SevenHigh.RealSiblings.P13C303
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C303
#print axioms SevenHigh.RealSiblings.P13C303.excluded

namespace SevenHigh.RealSiblings.P13C305
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C305
#print axioms SevenHigh.RealSiblings.P13C305.excluded

namespace SevenHigh.RealSiblings.P13C306
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13183, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13184 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13183, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree6 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C306
#print axioms SevenHigh.RealSiblings.P13C306.excluded

namespace SevenHigh.RealSiblings.P13C315
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13723, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13724 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13723, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C315
#print axioms SevenHigh.RealSiblings.P13C315.excluded

namespace SevenHigh.RealSiblings.P13C319
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [15493, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 15494 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [15493, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 15494 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C319
#print axioms SevenHigh.RealSiblings.P13C319.excluded

namespace SevenHigh.RealSiblings.P13C320
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [16381, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 16382 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [16381, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 16382 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C320
#print axioms SevenHigh.RealSiblings.P13C320.excluded

namespace SevenHigh.RealSiblings.P13C322
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [18541, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 18542 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [18541, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 18542 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C322
#print axioms SevenHigh.RealSiblings.P13C322.excluded

namespace SevenHigh.RealSiblings.P13C323
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9343, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9344 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9343, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9344 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C323
#print axioms SevenHigh.RealSiblings.P13C323.excluded

namespace SevenHigh.RealSiblings.P13C327
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [11467, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 11468 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [11467, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 11468 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C327
#print axioms SevenHigh.RealSiblings.P13C327.excluded

namespace SevenHigh.RealSiblings.P13C328
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13183, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13184 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13183, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13184 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C328
#print axioms SevenHigh.RealSiblings.P13C328.excluded

namespace SevenHigh.RealSiblings.P13C330
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13723, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 13724 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [13723, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 13724 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C330
#print axioms SevenHigh.RealSiblings.P13C330.excluded

namespace SevenHigh.RealSiblings.P13C282
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 2144 → False := by
  refine SevenHighStrong.sharpSound C [([16381, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 13183, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([16381, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 11467, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([13183, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724), ([15493, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15494), ([16381, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 8191, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([9343, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9344), ([11467, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 11468), ([13183, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724)] ?_ 64 [2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 2144 tree14 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h300 | h302 | h303 | h305 | h306 | h315 | h319 | h320 | h322 | h323 | h327 | h328 | h330
  · rcases h300 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C300.excluded C hs
  · rcases h302 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C302.excluded C hs
  · rcases h303 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C303.excluded C hs
  · rcases h305 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C305.excluded C hs
  · rcases h306 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C306.excluded C hs
  · rcases h315 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C315.excluded C hs
  · rcases h319 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C319.excluded C hs
  · rcases h320 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C320.excluded C hs
  · rcases h322 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C322.excluded C hs
  · rcases h323 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C323.excluded C hs
  · rcases h327 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C327.excluded C hs
  · rcases h328 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C328.excluded C hs
  · rcases h330 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C330.excluded C hs

end SevenHigh.RealSiblings.P13C282
#print axioms SevenHigh.RealSiblings.P13C282.excluded

namespace SevenHigh.RealSiblings.P13C331
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [8191, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 8192 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [8191, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 8192 tree4 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C331
#print axioms SevenHigh.RealSiblings.P13C331.excluded

namespace SevenHigh.RealSiblings.P13C338
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9343, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9344 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9343, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9344 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C338
#print axioms SevenHigh.RealSiblings.P13C338.excluded

namespace SevenHigh.RealSiblings.P13C339
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [9781, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 9782 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [9781, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 9782 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C339
#print axioms SevenHigh.RealSiblings.P13C339.excluded

namespace SevenHigh.RealSiblings.P13C340
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [487, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 488 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [487, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 488 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C340
#print axioms SevenHigh.RealSiblings.P13C340.excluded

namespace SevenHigh.RealSiblings.P13C341
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [127, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 128 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [127, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 128 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C341
#print axioms SevenHigh.RealSiblings.P13C341.excluded

namespace SevenHigh.RealSiblings.P13C342
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [103, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 104 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [103, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 104 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C342
#print axioms SevenHigh.RealSiblings.P13C342.excluded

namespace SevenHigh.RealSiblings.P13C344
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [73, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 74 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [73, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 74 tree5 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C344
#print axioms SevenHigh.RealSiblings.P13C344.excluded

namespace SevenHigh.RealSiblings.P13C350
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [103, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 104 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [103, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 104 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C350
#print axioms SevenHigh.RealSiblings.P13C350.excluded

namespace SevenHigh.RealSiblings.P13C352
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [67, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 68 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [67, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C352
#print axioms SevenHigh.RealSiblings.P13C352.excluded

namespace SevenHigh.RealSiblings.P13C356
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [73, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 74 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [73, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 74 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C356
#print axioms SevenHigh.RealSiblings.P13C356.excluded

namespace SevenHigh.RealSiblings.P13C358
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [61, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 62 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [61, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 62 tree12 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C358
#print axioms SevenHigh.RealSiblings.P13C358.excluded

namespace SevenHigh.RealSiblings.P13C372
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [67, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 68 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [67, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 68 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C372
#print axioms SevenHigh.RealSiblings.P13C372.excluded

namespace SevenHigh.RealSiblings.P13C375
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [73, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 74 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [73, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547] 74 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C375
#print axioms SevenHigh.RealSiblings.P13C375.excluded

namespace SevenHigh.RealSiblings.P13C377
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [47, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 48 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [47, 31, 19, 17, 13, 7, 5, 23, 137, 547] 48 tree3 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C377
#print axioms SevenHigh.RealSiblings.P13C377.excluded

namespace SevenHigh.RealSiblings.P13C381
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [61, 31, 19, 17, 13, 7, 5, 23, 137, 547] [3] 62 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [61, 31, 19, 17, 13, 7, 5, 23, 137, 547] 62 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C381
#print axioms SevenHigh.RealSiblings.P13C381.excluded

namespace SevenHigh.RealSiblings.P13C383
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [37, 19, 17, 13, 7, 5, 23, 137, 547] [3] 38 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [37, 19, 17, 13, 7, 5, 23, 137, 547] 38 tree2 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C383
#print axioms SevenHigh.RealSiblings.P13C383.excluded

namespace SevenHigh.RealSiblings.P13C386
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [29, 17, 13, 7, 5, 23, 137, 547] [3] 30 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [29, 17, 13, 7, 5, 23, 137, 547] 30 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C386
#print axioms SevenHigh.RealSiblings.P13C386.excluded

namespace SevenHigh.RealSiblings.P13C387
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [31, 17, 13, 7, 5, 23, 137, 547] [3] 32 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [31, 17, 13, 7, 5, 23, 137, 547] 32 tree1 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C387
#print axioms SevenHigh.RealSiblings.P13C387.excluded

namespace SevenHigh.RealSiblings.P13C389
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [19, 13, 7, 5, 23, 137, 547] [3] 20 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [19, 13, 7, 5, 23, 137, 547] 20 tree7 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C389
#print axioms SevenHigh.RealSiblings.P13C389.excluded

namespace SevenHigh.RealSiblings.P13C401
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [29, 13, 7, 5, 23, 137, 547] [3] 30 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 64 [29, 13, 7, 5, 23, 137, 547] 30 tree0 checked
  intro A B h
  simp at h

end SevenHigh.RealSiblings.P13C401
#print axioms SevenHigh.RealSiblings.P13C401.excluded

namespace SevenHigh.RealSiblings.P13C0
open SevenHigh

theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [13, 7, 5, 23, 137, 547] [3] 14 → False := by
  refine SevenHighStrong.sharpSound C [([499423, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 499424), ([524287, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 524288), ([770047, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 770048), ([1756483, 68071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 1756484), ([131071, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 131072), ([272287, 16381, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 272288), ([34303, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([68071, 15607, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68072), ([16381, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([34303, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 34304), ([50383, 13183, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 50384), ([15607, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15608), ([16381, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([26161, 9343, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 26162), ([9781, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9782), ([13183, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724), ([15607, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15608), ([16381, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 16382), ([18541, 8191, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 18542), ([9343, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9344), ([9781, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9782), ([13183, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13184), ([13723, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 13724), ([15607, 1951, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 15608), ([2143, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 2144), ([8191, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 8192), ([9343, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9344), ([9781, 127, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 9782), ([487, 103, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 488), ([127, 73, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 128), ([103, 67, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 104), ([73, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 74), ([103, 61, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 104), ([67, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68), ([73, 47, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 74), ([61, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 62), ([67, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 68), ([73, 37, 31, 19, 17, 13, 7, 5, 23, 137, 547], 74), ([47, 31, 19, 17, 13, 7, 5, 23, 137, 547], 48), ([61, 31, 19, 17, 13, 7, 5, 23, 137, 547], 62), ([37, 19, 17, 13, 7, 5, 23, 137, 547], 38), ([29, 17, 13, 7, 5, 23, 137, 547], 30), ([31, 17, 13, 7, 5, 23, 137, 547], 32), ([19, 13, 7, 5, 23, 137, 547], 20), ([29, 13, 7, 5, 23, 137, 547], 30)] ?_ 64 [13, 7, 5, 23, 137, 547] 14 tree17 checked
  intro A B h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h18 | h38 | h55 | h56 | h57 | h81 | h82 | h83 | h84 | h85 | h89 | h90 | h91 | h199 | h205 | h206 | h219 | h244 | h255 | h264 | h267 | h268 | h273 | h275 | h279 | h280 | h282 | h331 | h338 | h339 | h340 | h341 | h342 | h344 | h350 | h352 | h356 | h358 | h372 | h375 | h377 | h381 | h383 | h386 | h387 | h389 | h401
  · rcases h18 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C18.excluded C hs
  · rcases h38 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C38.excluded C hs
  · rcases h55 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C55.excluded C hs
  · rcases h56 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C56.excluded C hs
  · rcases h57 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C57.excluded C hs
  · rcases h81 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C81.excluded C hs
  · rcases h82 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C82.excluded C hs
  · rcases h83 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C83.excluded C hs
  · rcases h84 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C84.excluded C hs
  · rcases h85 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C85.excluded C hs
  · rcases h89 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C89.excluded C hs
  · rcases h90 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C90.excluded C hs
  · rcases h91 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C91.excluded C hs
  · rcases h199 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C199.excluded C hs
  · rcases h205 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C205.excluded C hs
  · rcases h206 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C206.excluded C hs
  · rcases h219 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C219.excluded C hs
  · rcases h244 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C244.excluded C hs
  · rcases h255 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C255.excluded C hs
  · rcases h264 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C264.excluded C hs
  · rcases h267 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C267.excluded C hs
  · rcases h268 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C268.excluded C hs
  · rcases h273 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C273.excluded C hs
  · rcases h275 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C275.excluded C hs
  · rcases h279 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C279.excluded C hs
  · rcases h280 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C280.excluded C hs
  · rcases h282 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C282.excluded C hs
  · rcases h331 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C331.excluded C hs
  · rcases h338 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C338.excluded C hs
  · rcases h339 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C339.excluded C hs
  · rcases h340 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C340.excluded C hs
  · rcases h341 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C341.excluded C hs
  · rcases h342 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C342.excluded C hs
  · rcases h344 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C344.excluded C hs
  · rcases h350 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C350.excluded C hs
  · rcases h352 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C352.excluded C hs
  · rcases h356 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C356.excluded C hs
  · rcases h358 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C358.excluded C hs
  · rcases h372 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C372.excluded C hs
  · rcases h375 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C375.excluded C hs
  · rcases h377 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C377.excluded C hs
  · rcases h381 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C381.excluded C hs
  · rcases h383 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C383.excluded C hs
  · rcases h386 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C386.excluded C hs
  · rcases h387 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C387.excluded C hs
  · rcases h389 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C389.excluded C hs
  · rcases h401 with ⟨rfl, rfl⟩
    exact SevenHigh.RealSiblings.P13C401.excluded C hs

end SevenHigh.RealSiblings.P13C0
#print axioms SevenHigh.RealSiblings.P13C0.excluded

namespace SevenHigh.RealSiblings
open SevenHigh

theorem initial_extends_eleven {m : Nat} {P : Finset Nat} (C : Ctx P m)
    (state : St P [23,137,547] [3] 3) : St P [11, 7, 5, 23, 137, 547] [3] 12 := by
  have s := InitialChildren.initial_extends_five_seven C state
  by_contra missing
  refine SevenHighStrong.sharpSound C [([11, 7, 5, 23, 137, 547], 12), ([13, 7, 5, 23, 137, 547], 14), ([17, 7, 5, 23, 137, 547], 18), ([19, 7, 5, 23, 137, 547], 20)] ?_ 3 [7, 5, 23, 137, 547] 8 root root_checked s
  intro X N h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    exact missing hs
  · rcases h with ⟨rfl, rfl⟩
    exact P13C0.excluded C hs
  · rcases h with ⟨rfl, rfl⟩
    exact P17C0.excluded C hs
  · rcases h with ⟨rfl, rfl⟩
    exact P19C0.excluded C hs

end SevenHigh.RealSiblings
#print axioms SevenHigh.RealSiblings.initial_extends_eleven

namespace SevenHigh.ElevenSiblings
open SevenHigh

theorem residual {m : Nat} {P : Finset Nat} (C : Ctx P m) (s : St P [11, 7, 5, 23, 137, 547] [3] 12) :
    St P [13, 11, 7, 5, 23, 137, 547] [3] 14 ∨ St P [17, 11, 7, 5, 23, 137, 547] [3] 18 := by
  by_contra missing
  refine SevenHighStrong.sharpSound C [([13, 11, 7, 5, 23, 137, 547], 14), ([17, 11, 7, 5, 23, 137, 547], 18)] ?_ 64 [11, 7, 5, 23, 137, 547] 12 tree39 checked s
  intro X N h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h
  · rcases h with ⟨rfl, rfl⟩
    exact missing (Or.inl hs)
  · rcases h with ⟨rfl, rfl⟩
    exact missing (Or.inr hs)

theorem initial_residual {m : Nat} {P : Finset Nat} (C : Ctx P m) (s : St P [23,137,547] [3] 3) :
    St P [13,11,7,5,23,137,547] [3] 14 ∨ St P [17,11,7,5,23,137,547] [3] 18 :=
  residual C (RealSiblings.initial_extends_eleven C s)

end SevenHigh.ElevenSiblings
#print axioms SevenHigh.ElevenSiblings.residual
#print axioms SevenHigh.ElevenSiblings.initial_residual
