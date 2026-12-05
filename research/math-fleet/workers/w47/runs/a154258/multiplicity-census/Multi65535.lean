module
prelude
public import SixLayers
public import AscendingShifts
import Init.RCases
import Init.Omega
public import CorePrefix
public import BitData65535

@[expose] public section
namespace A154258.Bits.Multiplicity.Bound65535
open A154258.Bits
abbrev P := Cert65535.P
def rows : List (Nat × Nat × Nat) := [(2,2,2), (3,3,2), (4,4,2), (5,2,3), (6,5,2), (7,4,3), (9,5,3), (10,2,4), (11,3,4), (12,4,4), (14,5,4), (17,6,4), (22,7,4), (25,8,3), (26,2,5), (27,3,5), (28,4,5), (30,5,5), (33,6,5), (35,9,2), (38,7,5), (43,9,4), (46,8,5), (56,10,2), (59,9,5), (64,10,4), (65,2,6), (67,4,6), (69,5,6), (77,7,6), (80,10,5), (85,8,6), (90,11,2), (93,11,3), (98,11,4), (114,11,5), (119,10,6), (145,12,2), (153,11,6), (169,12,5), (170,2,7), (171,3,7), (172,4,7), (174,5,7), (177,6,7), (182,7,7), (190,8,7), (203,9,7), (224,10,7), (237,13,3), (242,13,4), (258,11,7), (297,13,6), (313,12,7), (378,14,2), (381,14,3), (386,14,4), (402,13,7), (441,14,6), (442,2,8), (443,3,8), (444,4,8), (446,5,8), (449,6,8), (454,7,8), (462,8,8), (475,9,8), (496,10,8), (530,11,8), (546,14,7), (585,12,8), (619,15,4), (635,15,5), (674,13,8), (779,15,7), (818,14,8), (988,16,2), (991,16,3), (996,16,4), (1012,16,5), (1051,15,8), (1156,16,7), (1157,2,9), (1159,4,9), (1161,5,9), (1169,7,9), (1177,8,9), (1211,10,9), (1245,11,9), (1389,13,9), (1428,16,8), (1533,14,9), (1598,17,2), (1606,17,4), (1622,17,5), (1661,17,6), (2038,17,8), (2143,16,9), (2593,18,4), (2609,18,5), (2753,17,9), (3025,18,8), (3026,2,10), (3030,5,10), (3038,7,10), (3059,9,10), (3080,10,10), (3114,11,10), (3169,12,10), (3258,13,10), (3402,14,10), (3635,15,10), (4012,16,10), (4185,19,3), (4190,19,4), (4350,19,7), (6766,20,2), (6769,20,3), (6774,20,4), (6790,20,5), (6829,20,6), (6934,20,7), (7921,20,9), (7923,3,11), (7924,4,11), (7926,5,11), (7934,7,11), (7942,8,11), (7955,9,11), (8010,11,11), (8154,13,11), (8298,14,11), (8531,15,11), (8908,16,11), (9790,20,10), (10955,21,4), (11115,21,7), (11387,21,8), (13971,21,10), (17712,22,2), (17715,22,3), (17720,22,4), (17775,22,6), (20737,2,12), (20791,10,12), (20825,11,12), (20969,13,12), (21113,14,12), (22333,17,12), (25632,22,11), (27501,20,12), (28666,23,4), (28682,23,5), (28826,23,7), (46537,24,7), (46809,24,8), (54290,2,13), (54323,9,13)]
def cap : Nat := 2^(65535+1)-1
def lower (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 5
  | 1 => 7
  | 2 => 12
  | 3 => 61
  | 4 => 421
  | _ => 52342
def cover : Vector Nat 7 := layers P cap 6 (rows.map Prod.fst)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1200000

theorem checked_rows : rows.all Core.rowTest = true := by decide +kernel
theorem checked_distinct : (rows.map Prod.fst).Nodup :=
  nodup_of_ascending _ (by decide +kernel)
private theorem mask_one :
    (((sixLayers P cap (rows.map Prod.fst)).one ||| (2^5-1)) &&& cap) = cap := by
  decide +kernel

private theorem mask_two :
    (((sixLayers P cap (rows.map Prod.fst)).two ||| (2^7-1)) &&& cap) = cap := by
  decide +kernel

private theorem mask_three :
    (((sixLayers P cap (rows.map Prod.fst)).three ||| (2^12-1)) &&& cap) = cap := by
  decide +kernel

private theorem mask_four :
    (((sixLayers P cap (rows.map Prod.fst)).four ||| (2^61-1)) &&& cap) = cap := by
  decide +kernel

private theorem mask_five :
    (((sixLayers P cap (rows.map Prod.fst)).five ||| (2^421-1)) &&& cap) = cap := by
  decide +kernel

private theorem mask_six :
    (((sixLayers P cap (rows.map Prod.fst)).six ||| (2^52342-1)) &&& cap) = cap := by
  decide +kernel

theorem checked_masks : ∀ i : Fin 6,
    ((cover[i.val+1] ||| (2^(lower i)-1)) &&& cap) = cap := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := six_agree P cap (rows.map Prod.fst)
  intro ⟨i, hi⟩
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases cases with h | h | h | h | h | h
  · subst i
    change ((cover[1] ||| (2^5-1)) &&& cap) = cap
    rw [show cover[1] = _ from h1]
    exact mask_one
  · subst i
    change ((cover[2] ||| (2^7-1)) &&& cap) = cap
    rw [show cover[2] = _ from h2]
    exact mask_two
  · subst i
    change ((cover[3] ||| (2^12-1)) &&& cap) = cap
    rw [show cover[3] = _ from h3]
    exact mask_three
  · subst i
    change ((cover[4] ||| (2^61-1)) &&& cap) = cap
    rw [show cover[4] = _ from h4]
    exact mask_four
  · subst i
    change ((cover[5] ||| (2^421-1)) &&& cap) = cap
    rw [show cover[5] = _ from h5]
    exact mask_five
  · subst i
    change ((cover[6] ||| (2^52342-1)) &&& cap) = cap
    rw [show cover[6] = _ from h6]
    exact mask_six
end A154258.Bits.Multiplicity.Bound65535
#print axioms A154258.Bits.Multiplicity.Bound65535.checked_rows
#print axioms A154258.Bits.Multiplicity.Bound65535.checked_distinct
#print axioms A154258.Bits.Multiplicity.Bound65535.checked_masks
