import M2Coordinates
import MaskTable
import MatchWalk

namespace E19MatchTwo
open E19Enum

def vertexMasks : Array Nat := #[7,11,19,35,67,131,259,515,1027,13,21,37,69,133,261,517,1029,25,41,73,137,265,521,1033,49,81,145,273,529,1041,97,161,289,545,1057,193,321,577,1089,385,641,1153,769,1281,1537,14,22,38,70,134,262,518,1030,26,42,74,138,266,522,1034,50,82,146,274,530,1042,98,162,290,546,1058,194,322,578,1090,386,642,1154,770,1282,1538,28,44,76,140,268,524,1036,52,84,148,276,532,1044,100,164,292,548,1060,196,324,580,1092,388,644,1156,772,1284,1540,56,88,152,280,536,1048,104,168,296,552,1064,200,328,584,1096,392,648,1160,776,1288,1544,112,176,304,560,1072,208,336,592,1104,400,656,1168,784,1296,1552,224,352,608,1120,416,672,1184,800,1312,1568,448,704,1216,832,1344,1600,896,1408,1664,1792]

def vmask (i : Nat) := vertexMasks[i]?.getD 0

def pointPerm (w : Nat) := (List.range 11).map (fun v => (w >>> (10+4*v))%16)
def targetRow (w : Nat) := w/2%512

def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::xs => if a ≤ b then a::b::xs else b::insertNat a xs

def sorted (xs : List Nat) := xs.foldr insertNat []

def literal (next : Array State) (s : State) (t w : Nat) : Bool :=
  let p := pointPerm w
  permutationOK p && (next[targetRow w]? == some (sorted ((t::s).map (rawImage p))))

def apart (a b : Nat) : Bool := vmask a &&& vmask b == 0

def obstruction (s : State) (t i j : Nat) : Bool :=
  match s[i]?, s[j]? with
  | some a, some b => apart t a && apart t b && apart a b
  | _, _ => false

def accept (next : Array State) (s : State) (t w : Nat) : Bool :=
  if w%2 == 1 then obstruction s t (w/2%16) (w/32%16)
  else literal next s t w

def checkCell (next : Array State) (s tokens : State) : Bool :=
  let occupiedPairs := occupied s
  walk (fun t => occupiedPairs &&& MaskTable.get t == 0) (accept next s) (List.range 165) tokens

def checkChunk (cur next : Array State) (start : Nat) (records : Array (List Nat)) : Bool :=
  (List.range records.size).all fun k =>
    checkCell next (cur[start+k]?.getD []) (records[k]?.getD [])

theorem cellAccept {next : Array State} {s tokens : State} (h : checkCell next s tokens = true)
    {t : Nat} (ht : t < 165) (allowedT : allowed s t = true) : ∃ w, accept next s t w = true := by
  have paired : occupied s &&& MaskTable.get t == 0 := by
    simpa only [MaskTable.get_eq t ht, allowed, ht, decide_true, Bool.true_and] using allowedT
  exact walk_hit _ _ _ _ h t (List.mem_range.mpr ht) paired

theorem atChunk {cur next : Array State} {start : Nat} {records : Array (List Nat)}
    (h : checkChunk cur next start records = true) (j : Nat) (lo : start ≤ j)
    (hi : j < start+records.size) (s : State) (hr : cur[j]? = some s)
    (t : Nat) (ht : t < 165) (ok : allowed s t = true) : ∃ w, accept next s t w = true := by
  have offset : j-start < records.size := by omega
  have index : start+(j-start) = j := by omega
  have item := List.all_eq_true.mp h (j-start) (List.mem_range.mpr offset)
  have cell : checkCell next s (records[j-start]?.getD []) = true := by
    simpa only [index, hr, Option.getD_some] using item
  exact cellAccept cell ht ok

end E19MatchTwo
