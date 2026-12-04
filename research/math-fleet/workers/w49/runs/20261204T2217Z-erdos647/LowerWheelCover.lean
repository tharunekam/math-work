module

public import SizeAwareWheelCover

@[expose] public section
namespace W49.LowerWheelCover

private def blockSize : ℕ := 65536

private def BlockOK (rules : List (ℕ × ℕ)) (start width : ℕ) : Prop :=
  W49.SizeAwareWheelCover.unionMask start width rules % 2^width = 2^width-1

private instance (rules : List (ℕ × ℕ)) (start width : ℕ) : Decidable (BlockOK rules start width) := by
  unfold BlockOK
  infer_instance

private theorem stage_excludes (rules : List (ℕ × ℕ)) (start blocks tail : ℕ)
    (full : ∀ j < blocks, BlockOK rules (start+j*blockSize) blockSize)
    (last : BlockOK rules (start+blocks*blockSize) tail) (short : tail ≤ blockSize)
    {t : ℕ} (lo : start ≤ t) (hi : t < start+blocks*blockSize+tail) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  let j := (t-start)/65536
  let i := (t-start)%65536
  have fit : i < blockSize := by dsimp [i, blockSize]; omega
  have split : start+j*blockSize+i = t := by dsimp [j, i, blockSize]; omega
  by_cases early : j < blocks
  · have out := W49.SizeAwareWheelCover.covered rules (full j early) i fit
    rwa [split] at out
  · have only : j = blocks := by dsimp [j, blockSize] at *; omega
    have small : i < tail := by dsimp [j, i, blockSize] at *; omega
    have out := W49.SizeAwareWheelCover.covered rules last i small
    rw [← only, split] at out
    exact out


private def rules0 : List (ℕ × ℕ) := [
  (17, 14), (19, 16)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem full0 (j : ℕ) (bound : j < 0) :
    BlockOK rules0 (1+j*blockSize) blockSize := by
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem last0 :
    BlockOK rules0 (1+0*blockSize) 2 := by decide +kernel

private theorem stage0 {t : ℕ} (lo : 1 ≤ t) (hi : t ≤ 2) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  exact stage_excludes rules0 1 0 2 full0 last0
    (by decide) lo (by dsimp [blockSize]; omega)

private def rules1 : List (ℕ × ℕ) := [
  (17, 14), (19, 16), (23, 17), (31, 2)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem full1 (j : ℕ) (bound : j < 0) :
    BlockOK rules1 (3+j*blockSize) blockSize := by
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem last1 :
    BlockOK rules1 (3+0*blockSize) 25 := by decide +kernel

private theorem stage1 {t : ℕ} (lo : 3 ≤ t) (hi : t ≤ 27) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  exact stage_excludes rules1 3 0 25 full1 last1
    (by decide) lo (by dsimp [blockSize]; omega)

private def rules2 : List (ℕ × ℕ) := [
  (17, 14), (19, 16), (23, 17), (29, 5), (31, 2), (41, 15)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem full2 (j : ℕ) (bound : j < 0) :
    BlockOK rules2 (28+j*blockSize) blockSize := by
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem last2 :
    BlockOK rules2 (28+0*blockSize) 250 := by decide +kernel

private theorem stage2 {t : ℕ} (lo : 28 ≤ t) (hi : t ≤ 277) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  exact stage_excludes rules2 28 0 250 full2 last2
    (by decide) lo (by dsimp [blockSize]; omega)

private def rules3 : List (ℕ × ℕ) := [
  (17, 14), (19, 16), (23, 17), (29, 5), (31, 2), (37, 24), (41, 15),
  (43, 28), (47, 30), (53, 49), (59, 54), (97, 39), (313, 71)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem full3 (j : ℕ) (bound : j < 0) :
    BlockOK rules3 (278+j*blockSize) blockSize := by
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem last3 :
    BlockOK rules3 (278+0*blockSize) 2498 := by decide +kernel

private theorem stage3 {t : ℕ} (lo : 278 ≤ t) (hi : t ≤ 2775) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  exact stage_excludes rules3 278 0 2498 full3 last3
    (by decide) lo (by dsimp [blockSize]; omega)

private def rules4 : List (ℕ × ℕ) := [
  (17, 14), (19, 16), (23, 17), (29, 5), (31, 2), (37, 24), (41, 15),
  (43, 28), (47, 30), (53, 49), (59, 54), (61, 37), (67, 2), (71, 69),
  (73, 16), (79, 27), (83, 67), (89, 88), (97, 39), (101, 63), (107, 20),
  (109, 91), (113, 38), (131, 106), (137, 74), (139, 56), (163, 79), (173, 1),
  (277, 114), (337, 63)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem full4 (j : ℕ) (bound : j < 0) :
    BlockOK rules4 (2776+j*blockSize) blockSize := by
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem last4 :
    BlockOK rules4 (2776+0*blockSize) 24975 := by decide +kernel

private theorem stage4 {t : ℕ} (lo : 2776 ≤ t) (hi : t ≤ 27750) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  exact stage_excludes rules4 2776 0 24975 full4 last4
    (by decide) lo (by dsimp [blockSize]; omega)

private def rules5 : List (ℕ × ℕ) := [
  (17, 14), (19, 16), (23, 17), (29, 5), (31, 2), (37, 24), (41, 15),
  (43, 28), (47, 30), (53, 49), (59, 54), (61, 37), (67, 2), (71, 69),
  (73, 16), (79, 27), (83, 67), (89, 88), (97, 39), (101, 63), (103, 64),
  (107, 20), (109, 91), (113, 38), (127, 25), (131, 106), (137, 74), (139, 56),
  (149, 128), (151, 100), (157, 7), (163, 79), (167, 122), (173, 1), (179, 38),
  (181, 148), (191, 67), (193, 20), (197, 109), (199, 48), (223, 195), (227, 45),
  (229, 221), (241, 89), (251, 142), (257, 95), (263, 121), (271, 120), (281, 231),
  (283, 269), (313, 71), (359, 222), (431, 49), (449, 12), (797, 213)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group5_0 (i : Fin 3) : BlockOK rules5 (27751+(0+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 3, BlockOK rules5 (27751+(0+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem full5 (j : ℕ) (bound : j < 3) :
    BlockOK rules5 (27751+j*blockSize) blockSize := by
  by_cases below0 : j < 3
  · let i : Fin 3 := ⟨j-0, by omega⟩
    have eq : 0+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group5_0 i
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem last5 :
    BlockOK rules5 (27751+3*blockSize) 53142 := by decide +kernel

private theorem stage5 {t : ℕ} (lo : 27751 ≤ t) (hi : t ≤ 277500) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  exact stage_excludes rules5 27751 3 53142 full5 last5
    (by decide) lo (by dsimp [blockSize]; omega)

private def rules6 : List (ℕ × ℕ) := [
  (17, 14), (19, 16), (23, 17), (29, 5), (31, 2), (37, 24), (41, 15),
  (43, 28), (47, 30), (53, 49), (59, 54), (61, 37), (67, 2), (71, 69),
  (73, 16), (79, 27), (83, 67), (89, 88), (97, 39), (101, 63), (103, 64),
  (107, 20), (109, 91), (113, 38), (127, 25), (131, 106), (137, 74), (139, 56),
  (149, 128), (151, 100), (157, 7), (163, 79), (167, 122), (173, 1), (179, 38),
  (181, 148), (191, 67), (193, 20), (197, 109), (199, 48), (211, 113), (223, 195),
  (227, 45), (229, 221), (233, 64), (239, 216), (241, 89), (251, 142), (257, 95),
  (263, 121), (269, 78), (271, 120), (277, 114), (281, 231), (283, 269), (293, 166),
  (307, 217), (311, 304), (313, 71), (331, 224), (337, 63), (347, 2), (349, 20),
  (353, 333), (359, 222), (373, 151), (379, 368), (383, 285), (389, 8), (401, 75),
  (409, 66), (419, 21), (431, 49), (433, 229), (443, 108), (449, 12), (461, 224),
  (467, 168), (479, 104), (491, 361), (499, 213), (503, 382), (509, 212), (523, 161),
  (541, 531), (547, 334), (557, 469), (563, 183), (577, 442), (587, 253), (599, 375),
  (601, 303), (607, 187), (659, 624), (773, 49), (787, 485), (853, 643), (857, 504),
  (863, 833), (941, 372), (1063, 709), (1091, 162), (1423, 217), (1543, 1321), (5531, 5459),
  (7459, 3015)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group6_0 (i : Fin 8) : BlockOK rules6 (277501+(0+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules6 (277501+(0+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group6_8 (i : Fin 8) : BlockOK rules6 (277501+(8+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules6 (277501+(8+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group6_16 (i : Fin 8) : BlockOK rules6 (277501+(16+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules6 (277501+(16+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group6_24 (i : Fin 8) : BlockOK rules6 (277501+(24+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules6 (277501+(24+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group6_32 (i : Fin 6) : BlockOK rules6 (277501+(32+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 6, BlockOK rules6 (277501+(32+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem full6 (j : ℕ) (bound : j < 38) :
    BlockOK rules6 (277501+j*blockSize) blockSize := by
  by_cases below0 : j < 8
  · let i : Fin 8 := ⟨j-0, by omega⟩
    have eq : 0+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group6_0 i
  by_cases below8 : j < 16
  · let i : Fin 8 := ⟨j-8, by omega⟩
    have eq : 8+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group6_8 i
  by_cases below16 : j < 24
  · let i : Fin 8 := ⟨j-16, by omega⟩
    have eq : 16+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group6_16 i
  by_cases below24 : j < 32
  · let i : Fin 8 := ⟨j-24, by omega⟩
    have eq : 24+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group6_24 i
  by_cases below32 : j < 38
  · let i : Fin 6 := ⟨j-32, by omega⟩
    have eq : 32+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group6_32 i
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem last6 :
    BlockOK rules6 (277501+38*blockSize) 7134 := by decide +kernel

private theorem stage6 {t : ℕ} (lo : 277501 ≤ t) (hi : t ≤ 2775002) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  exact stage_excludes rules6 277501 38 7134 full6 last6
    (by decide) lo (by dsimp [blockSize]; omega)

private def rules7 : List (ℕ × ℕ) := [
  (17, 14), (19, 16), (23, 17), (29, 5), (31, 2), (37, 24), (41, 15),
  (43, 28), (47, 30), (53, 49), (59, 54), (61, 37), (67, 2), (71, 69),
  (73, 16), (79, 27), (83, 67), (89, 88), (97, 39), (101, 63), (103, 64),
  (107, 20), (109, 91), (113, 38), (127, 25), (131, 106), (137, 74), (139, 56),
  (149, 128), (151, 100), (157, 7), (163, 79), (167, 122), (173, 1), (179, 38),
  (181, 148), (191, 67), (193, 20), (197, 109), (199, 48), (211, 113), (223, 195),
  (227, 45), (229, 221), (233, 64), (239, 216), (241, 89), (251, 142), (257, 95),
  (263, 121), (269, 78), (271, 120), (277, 114), (281, 231), (283, 269), (293, 166),
  (307, 217), (311, 304), (313, 71), (317, 147), (331, 224), (337, 63), (347, 2),
  (349, 20), (353, 333), (359, 222), (367, 313), (373, 151), (379, 368), (383, 285),
  (389, 8), (397, 154), (401, 75), (409, 66), (419, 21), (421, 342), (431, 49),
  (433, 229), (439, 186), (443, 108), (449, 12), (457, 118), (461, 224), (463, 111),
  (467, 168), (479, 104), (487, 73), (491, 361), (499, 213), (503, 382), (509, 212),
  (521, 209), (523, 161), (541, 531), (547, 334), (557, 469), (563, 183), (569, 199),
  (571, 271), (577, 442), (587, 253), (593, 29), (599, 375), (601, 303), (607, 187),
  (613, 270), (617, 135), (619, 176), (631, 246), (641, 201), (643, 581), (647, 34),
  (653, 34), (659, 624), (661, 23), (673, 470), (677, 38), (683, 401), (691, 99),
  (701, 381), (709, 132), (719, 51), (727, 47), (733, 162), (739, 595), (751, 194),
  (757, 730), (761, 359), (769, 373), (773, 49), (787, 485), (797, 213), (809, 572),
  (811, 191), (821, 654), (827, 433), (829, 13), (853, 643), (857, 504), (859, 407),
  (863, 833), (877, 252), (881, 540), (883, 46), (887, 41), (911, 467), (919, 599),
  (929, 414), (941, 372), (947, 411), (953, 416), (967, 409), (971, 204), (977, 530),
  (997, 988), (1009, 858), (1013, 412), (1021, 366), (1031, 465), (1033, 579), (1039, 6),
  (1063, 709), (1069, 10), (1091, 162), (1093, 520), (1097, 853), (1103, 780), (1163, 732),
  (1181, 1021), (1187, 1097), (1193, 661), (1201, 1181), (1217, 599), (1223, 682), (1231, 343),
  (1249, 877), (1279, 366), (1283, 244), (1291, 151), (1297, 1127), (1301, 153), (1319, 889),
  (1367, 1178), (1381, 1040), (1399, 637), (1409, 299), (1429, 947), (1433, 1306), (1471, 42),
  (1481, 385), (1493, 1261), (1553, 364), (1559, 27), (1663, 371), (1693, 1659), (1753, 895),
  (1759, 1003), (1801, 439), (2003, 523), (2011, 1975), (2029, 296), (2063, 1790), (2141, 137),
  (2207, 1444), (2237, 1675), (2273, 1600), (2293, 2095), (2393, 1855), (2437, 964), (2477, 968),
  (2803, 763), (2837, 2744), (2887, 2119), (3257, 307), (3259, 664), (3433, 2681), (3469, 2977),
  (3527, 809), (3539, 1403), (3967, 3201), (4049, 4048), (4337, 1271), (4919, 1507), (6553, 834),
  (8719, 7457), (9013, 8844), (11087, 2388), (18973, 14043), (31891, 6916), (54829, 6392)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_0 (i : Fin 8) : BlockOK rules7 (2775003+(0+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(0+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_8 (i : Fin 8) : BlockOK rules7 (2775003+(8+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(8+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_16 (i : Fin 8) : BlockOK rules7 (2775003+(16+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(16+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_24 (i : Fin 8) : BlockOK rules7 (2775003+(24+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(24+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_32 (i : Fin 8) : BlockOK rules7 (2775003+(32+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(32+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_40 (i : Fin 8) : BlockOK rules7 (2775003+(40+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(40+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_48 (i : Fin 8) : BlockOK rules7 (2775003+(48+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(48+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_56 (i : Fin 8) : BlockOK rules7 (2775003+(56+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(56+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_64 (i : Fin 8) : BlockOK rules7 (2775003+(64+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(64+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_72 (i : Fin 8) : BlockOK rules7 (2775003+(72+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(72+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_80 (i : Fin 8) : BlockOK rules7 (2775003+(80+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(80+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_88 (i : Fin 8) : BlockOK rules7 (2775003+(88+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(88+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_96 (i : Fin 8) : BlockOK rules7 (2775003+(96+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(96+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_104 (i : Fin 8) : BlockOK rules7 (2775003+(104+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(104+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_112 (i : Fin 8) : BlockOK rules7 (2775003+(112+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(112+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_120 (i : Fin 8) : BlockOK rules7 (2775003+(120+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(120+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_128 (i : Fin 8) : BlockOK rules7 (2775003+(128+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(128+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_136 (i : Fin 8) : BlockOK rules7 (2775003+(136+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(136+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_144 (i : Fin 8) : BlockOK rules7 (2775003+(144+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(144+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_152 (i : Fin 8) : BlockOK rules7 (2775003+(152+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(152+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_160 (i : Fin 8) : BlockOK rules7 (2775003+(160+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(160+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_168 (i : Fin 8) : BlockOK rules7 (2775003+(168+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(168+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_176 (i : Fin 8) : BlockOK rules7 (2775003+(176+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(176+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_184 (i : Fin 8) : BlockOK rules7 (2775003+(184+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(184+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_192 (i : Fin 8) : BlockOK rules7 (2775003+(192+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(192+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_200 (i : Fin 8) : BlockOK rules7 (2775003+(200+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(200+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_208 (i : Fin 8) : BlockOK rules7 (2775003+(208+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(208+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_216 (i : Fin 8) : BlockOK rules7 (2775003+(216+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(216+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_224 (i : Fin 8) : BlockOK rules7 (2775003+(224+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(224+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_232 (i : Fin 8) : BlockOK rules7 (2775003+(232+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(232+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_240 (i : Fin 8) : BlockOK rules7 (2775003+(240+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(240+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_248 (i : Fin 8) : BlockOK rules7 (2775003+(248+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(248+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_256 (i : Fin 8) : BlockOK rules7 (2775003+(256+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(256+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_264 (i : Fin 8) : BlockOK rules7 (2775003+(264+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(264+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_272 (i : Fin 8) : BlockOK rules7 (2775003+(272+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(272+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_280 (i : Fin 8) : BlockOK rules7 (2775003+(280+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(280+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_288 (i : Fin 8) : BlockOK rules7 (2775003+(288+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(288+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_296 (i : Fin 8) : BlockOK rules7 (2775003+(296+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(296+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_304 (i : Fin 8) : BlockOK rules7 (2775003+(304+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(304+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_312 (i : Fin 8) : BlockOK rules7 (2775003+(312+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(312+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_320 (i : Fin 8) : BlockOK rules7 (2775003+(320+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(320+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_328 (i : Fin 8) : BlockOK rules7 (2775003+(328+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(328+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_336 (i : Fin 8) : BlockOK rules7 (2775003+(336+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(336+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_344 (i : Fin 8) : BlockOK rules7 (2775003+(344+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(344+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_352 (i : Fin 8) : BlockOK rules7 (2775003+(352+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(352+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_360 (i : Fin 8) : BlockOK rules7 (2775003+(360+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(360+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_368 (i : Fin 8) : BlockOK rules7 (2775003+(368+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 8, BlockOK rules7 (2775003+(368+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem group7_376 (i : Fin 5) : BlockOK rules7 (2775003+(376+i.val)*blockSize) blockSize :=
  (by decide +kernel : ∀ i : Fin 5, BlockOK rules7 (2775003+(376+i.val)*blockSize) blockSize) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem full7 (j : ℕ) (bound : j < 381) :
    BlockOK rules7 (2775003+j*blockSize) blockSize := by
  by_cases below0 : j < 8
  · let i : Fin 8 := ⟨j-0, by omega⟩
    have eq : 0+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_0 i
  by_cases below8 : j < 16
  · let i : Fin 8 := ⟨j-8, by omega⟩
    have eq : 8+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_8 i
  by_cases below16 : j < 24
  · let i : Fin 8 := ⟨j-16, by omega⟩
    have eq : 16+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_16 i
  by_cases below24 : j < 32
  · let i : Fin 8 := ⟨j-24, by omega⟩
    have eq : 24+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_24 i
  by_cases below32 : j < 40
  · let i : Fin 8 := ⟨j-32, by omega⟩
    have eq : 32+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_32 i
  by_cases below40 : j < 48
  · let i : Fin 8 := ⟨j-40, by omega⟩
    have eq : 40+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_40 i
  by_cases below48 : j < 56
  · let i : Fin 8 := ⟨j-48, by omega⟩
    have eq : 48+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_48 i
  by_cases below56 : j < 64
  · let i : Fin 8 := ⟨j-56, by omega⟩
    have eq : 56+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_56 i
  by_cases below64 : j < 72
  · let i : Fin 8 := ⟨j-64, by omega⟩
    have eq : 64+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_64 i
  by_cases below72 : j < 80
  · let i : Fin 8 := ⟨j-72, by omega⟩
    have eq : 72+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_72 i
  by_cases below80 : j < 88
  · let i : Fin 8 := ⟨j-80, by omega⟩
    have eq : 80+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_80 i
  by_cases below88 : j < 96
  · let i : Fin 8 := ⟨j-88, by omega⟩
    have eq : 88+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_88 i
  by_cases below96 : j < 104
  · let i : Fin 8 := ⟨j-96, by omega⟩
    have eq : 96+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_96 i
  by_cases below104 : j < 112
  · let i : Fin 8 := ⟨j-104, by omega⟩
    have eq : 104+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_104 i
  by_cases below112 : j < 120
  · let i : Fin 8 := ⟨j-112, by omega⟩
    have eq : 112+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_112 i
  by_cases below120 : j < 128
  · let i : Fin 8 := ⟨j-120, by omega⟩
    have eq : 120+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_120 i
  by_cases below128 : j < 136
  · let i : Fin 8 := ⟨j-128, by omega⟩
    have eq : 128+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_128 i
  by_cases below136 : j < 144
  · let i : Fin 8 := ⟨j-136, by omega⟩
    have eq : 136+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_136 i
  by_cases below144 : j < 152
  · let i : Fin 8 := ⟨j-144, by omega⟩
    have eq : 144+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_144 i
  by_cases below152 : j < 160
  · let i : Fin 8 := ⟨j-152, by omega⟩
    have eq : 152+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_152 i
  by_cases below160 : j < 168
  · let i : Fin 8 := ⟨j-160, by omega⟩
    have eq : 160+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_160 i
  by_cases below168 : j < 176
  · let i : Fin 8 := ⟨j-168, by omega⟩
    have eq : 168+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_168 i
  by_cases below176 : j < 184
  · let i : Fin 8 := ⟨j-176, by omega⟩
    have eq : 176+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_176 i
  by_cases below184 : j < 192
  · let i : Fin 8 := ⟨j-184, by omega⟩
    have eq : 184+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_184 i
  by_cases below192 : j < 200
  · let i : Fin 8 := ⟨j-192, by omega⟩
    have eq : 192+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_192 i
  by_cases below200 : j < 208
  · let i : Fin 8 := ⟨j-200, by omega⟩
    have eq : 200+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_200 i
  by_cases below208 : j < 216
  · let i : Fin 8 := ⟨j-208, by omega⟩
    have eq : 208+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_208 i
  by_cases below216 : j < 224
  · let i : Fin 8 := ⟨j-216, by omega⟩
    have eq : 216+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_216 i
  by_cases below224 : j < 232
  · let i : Fin 8 := ⟨j-224, by omega⟩
    have eq : 224+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_224 i
  by_cases below232 : j < 240
  · let i : Fin 8 := ⟨j-232, by omega⟩
    have eq : 232+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_232 i
  by_cases below240 : j < 248
  · let i : Fin 8 := ⟨j-240, by omega⟩
    have eq : 240+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_240 i
  by_cases below248 : j < 256
  · let i : Fin 8 := ⟨j-248, by omega⟩
    have eq : 248+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_248 i
  by_cases below256 : j < 264
  · let i : Fin 8 := ⟨j-256, by omega⟩
    have eq : 256+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_256 i
  by_cases below264 : j < 272
  · let i : Fin 8 := ⟨j-264, by omega⟩
    have eq : 264+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_264 i
  by_cases below272 : j < 280
  · let i : Fin 8 := ⟨j-272, by omega⟩
    have eq : 272+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_272 i
  by_cases below280 : j < 288
  · let i : Fin 8 := ⟨j-280, by omega⟩
    have eq : 280+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_280 i
  by_cases below288 : j < 296
  · let i : Fin 8 := ⟨j-288, by omega⟩
    have eq : 288+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_288 i
  by_cases below296 : j < 304
  · let i : Fin 8 := ⟨j-296, by omega⟩
    have eq : 296+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_296 i
  by_cases below304 : j < 312
  · let i : Fin 8 := ⟨j-304, by omega⟩
    have eq : 304+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_304 i
  by_cases below312 : j < 320
  · let i : Fin 8 := ⟨j-312, by omega⟩
    have eq : 312+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_312 i
  by_cases below320 : j < 328
  · let i : Fin 8 := ⟨j-320, by omega⟩
    have eq : 320+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_320 i
  by_cases below328 : j < 336
  · let i : Fin 8 := ⟨j-328, by omega⟩
    have eq : 328+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_328 i
  by_cases below336 : j < 344
  · let i : Fin 8 := ⟨j-336, by omega⟩
    have eq : 336+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_336 i
  by_cases below344 : j < 352
  · let i : Fin 8 := ⟨j-344, by omega⟩
    have eq : 344+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_344 i
  by_cases below352 : j < 360
  · let i : Fin 8 := ⟨j-352, by omega⟩
    have eq : 352+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_352 i
  by_cases below360 : j < 368
  · let i : Fin 8 := ⟨j-360, by omega⟩
    have eq : 360+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_360 i
  by_cases below368 : j < 376
  · let i : Fin 8 := ⟨j-368, by omega⟩
    have eq : 368+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_368 i
  by_cases below376 : j < 381
  · let i : Fin 5 := ⟨j-376, by omega⟩
    have eq : 376+i.val = j := by dsimp [i]; omega
    simpa only [eq] using group7_376 i
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem last7 :
    BlockOK rules7 (2775003+381*blockSize) 5809 := by decide +kernel

private theorem stage7 {t : ℕ} (lo : 2775003 ≤ t) (hi : t ≤ 27750027) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  exact stage_excludes rules7 2775003 381 5809 full7 last7
    (by decide) lo (by dsimp [blockSize]; omega)

/-- Every positive wheel multiplier below the 10¹³ endpoint fails the canonical bound. -/
theorem wheel_prefix_exclusion {t : ℕ} (lo : 1 ≤ t) (hi : t ≤ 27750027) :
    ¬ W49.FrontierWheelMath.Good (360360*t) := by
  by_cases in0 : t ≤ 2
  · exact stage0 (by omega) in0
  by_cases in1 : t ≤ 27
  · exact stage1 (by omega) in1
  by_cases in2 : t ≤ 277
  · exact stage2 (by omega) in2
  by_cases in3 : t ≤ 2775
  · exact stage3 (by omega) in3
  by_cases in4 : t ≤ 27750
  · exact stage4 (by omega) in4
  by_cases in5 : t ≤ 277500
  · exact stage5 (by omega) in5
  by_cases in6 : t ≤ 2775002
  · exact stage6 (by omega) in6
  exact stage7 (by omega) hi

#print axioms W49.LowerWheelCover.wheel_prefix_exclusion

end W49.LowerWheelCover
