import FleetHelpers.FiveCoverBoxDual

namespace FleetHelpers.FiveCoverBoxPilot

open FleetHelpers.FiveCoverBoxDual

-- The actual nonzero-weight rows of the z=1,c=6,q=0 root leaf.
def masks : Array Nat := #[7, 11, 19, 35, 67, 131, 259, 515, 1027, 2051, 13, 21, 37, 69, 133, 261, 517, 1029, 2053, 25, 41, 73, 137, 265, 521, 1033, 2057, 49, 81, 145, 273, 529, 1041, 2065, 97, 161, 289, 545, 1057, 2081, 193, 321, 577, 1089, 2113, 385, 641, 1153, 2177, 769, 1281, 2305, 1537, 2561, 3073, 14, 22, 38, 70, 134, 262, 518, 1030, 2054, 26, 42, 74, 138, 266, 522, 1034, 2058, 50, 82, 146, 274, 530, 1042, 2066, 98, 162, 290, 546, 1058, 2082, 194, 322, 578, 1090, 2114, 386, 642, 1154, 2178, 770, 1282, 2306, 1538, 2562, 3074, 28, 44, 76, 140, 268, 524, 1036, 2060, 52, 84, 148, 276, 532, 1044, 2068, 100, 164, 292, 548, 1060, 2084, 196, 324, 580, 1092, 2116, 388, 644, 1156, 2180, 772, 1284, 2308, 1540, 2564, 3076, 56, 88, 152, 280, 536, 1048, 2072, 104, 168, 296, 552, 1064, 2088, 200, 328, 584, 1096, 2120, 392, 648, 1160, 2184, 776, 1288, 2312, 1544, 2568, 3080, 112, 176, 304, 560, 1072, 2096, 208, 336, 592, 1104, 2128, 400, 656, 1168, 2192, 784, 1296, 2320, 1552, 2576, 3088, 224, 352, 608, 1120, 2144, 416, 672, 1184, 2208, 800, 1312, 2336, 1568, 2592, 3104, 448, 704, 1216, 2240, 832, 1344, 2368, 1600, 2624, 3136, 896, 1408, 2432, 1664, 2688, 3200, 1792, 2816, 3328, 3584]

def mask (i : Fin 220) : Nat := masks[i.val]!

def lowCount (t : Nat) : Nat :=
  (if t.testBit 9 then 1 else 0) +
  (if t.testBit 10 then 1 else 0) +
  (if t.testBit 11 then 1 else 0)

def matrix (j : Fin 14) (i : Fin 220) : ℤ :=
  let t := mask i
  if j.val < 9 then (if t.testBit j.val then 1 else 0)
  else if j.val < 12 then (if t.testBit j.val then -1 else 0)
  else if j.val = 12 then
    (if t < 512 then -1 else if t < 1024 then -30 else 0)
  else if lowCount t = 2 then 1 else 0

def rhs (j : Fin 14) : ℤ :=
  if j.val < 9 then 10 else if j.val < 12 then -9
  else if j.val = 12 then -30 else 6

def weights (j : Fin 14) : Nat :=
  if j.val < 9 then 476 else if j.val < 12 then 952 else 1429

def lo (i : Fin 220) : ℤ := if mask i = 3584 then 1 else 0

def hi (i : Fin 220) : ℤ :=
  if 512 ≤ mask i ∧ mask i < 1024 then 0 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pilot_valid :
    check matrix rhs lo hi (.leaf weights) = true := by
  decide +kernel

theorem pilot_impossible (x : Fin 220 → ℤ)
    (hr : ∀ j, dot (matrix j) x ≤ rhs j)
    (hl : ∀ i, lo i ≤ x i) (hh : ∀ i, x i ≤ hi i) :
    False :=
  impossible matrix rhs weights x lo hi hr hl hh (of_decide_eq_true pilot_valid)

end FleetHelpers.FiveCoverBoxPilot
