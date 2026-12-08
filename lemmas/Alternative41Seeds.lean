import Init

namespace Alternative41Seeds

def anchorProduct (j : Nat) : Nat := #[1, 1303, 3301, 3361, 8191, 4301203, 4379383, 10672873, 11094661, 27038491, 27529951, 14456343283, 35231153773, 35871526153, 90876368251, 118411907831053][j]?.getD 0

def base (j b c : Nat) := 2^b*41^c*anchorProduct j-1
def small : List Nat := [41983, 131071, 166783, 541363, 671743, 524221, 1048573, 2096893]
def medium : List Nat := [262111, 524287, 1048447]
def coeff (p : Nat) := if p ∈ small then 34 else if p ∈ medium then 49 else 64
def scale : Nat := 10^12
def price (p : Nat) := scale*coeff p/(32*(p-1))+1

private def divisorAt (i : Nat) : Nat :=
  let j := i % 25
  match i / 25 with
  | 0 => #[0, 3, 0, 3, 1231, 0, 0, 3, 31, 3, 0, 3, 7, 3, 7, 3, 5, 3, 5, 3, 0, 3, 0, 3, 0][j]?.getD 0
  | 1 => #[3, 43, 3, 163, 3, 0, 3, 103, 3, 73, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 0, 3, 389, 3][j]?.getD 0
  | 2 => #[23, 3, 17, 3, 0, 3, 5, 3, 5, 3, 0, 3, 0, 3, 1289, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 3 => #[3, 5, 3, 5, 3, 0, 3, 73, 3, 337, 3, 0, 3, 43, 3, 0, 3, 17, 3, 0, 3, 5, 3, 5, 3][j]?.getD 0
  | 4 => #[7, 3, 7, 3, 7, 3, 0, 3, 31, 3, 47, 3, 199, 3, 0, 3, 5, 3, 5, 3, 31, 3, 193, 3, 73][j]?.getD 0
  | 5 => #[5, 3, 5, 3, 5, 3, 97, 3, 31, 3, 7, 3, 7, 3, 7, 3, 691, 3, 17, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 6 => #[3, 29, 3, 137, 3, 0, 3, 0, 3, 0, 3, 0, 3, 433, 3, 5, 3, 5, 3, 5, 3, 293, 3, 59, 3][j]?.getD 0
  | 7 => #[67, 3, 0, 3, 419, 3, 173, 3, 17, 3, 5, 3, 5, 3, 5, 3, 251, 3, 107, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 8 => #[3, 863, 3, 0, 3, 5, 3, 5, 3, 5, 3, 1447, 3, 401, 3, 53, 3, 0, 3, 0, 3, 991, 3, 17, 3][j]?.getD 0
  | 9 => #[5, 3, 5, 3, 5, 3, 463, 3, 31, 3, 227, 3, 0, 3, 0, 3, 67, 3, 439, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 10 => #[7, 3, 7, 3, 7, 3, 0, 3, 1597, 3, 0, 3, 19, 3, 73, 3, 5, 3, 5, 3, 73, 3, 523, 3, 0][j]?.getD 0
  | 11 => #[3, 17, 3, 71, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 701, 3, 59, 3, 0, 3, 0, 3, 101, 3][j]?.getD 0
  | 12 => #[19, 3, 23, 3, 0, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 17, 3, 563, 3, 709, 3, 0, 3, 0][j]?.getD 0
  | 13 => #[3, 5, 3, 5, 3, 191, 3, 479, 3, 349, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3][j]?.getD 0
  | 14 => #[41, 3, 19, 3, 23, 3, 17, 3, 0, 3, 23, 3, 61, 3, 0, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 15 => #[11, 3, 239, 3, 23, 3, 29, 3, 11, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 131, 3, 11, 3, 0][j]?.getD 0
  | 16 => #[3, 1559, 3, 0, 3, 67, 3, 47, 3, 0, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 0, 3, 13, 3][j]?.getD 0
  | 17 => #[11, 3, 13, 3, 71, 3, 5, 3, 5, 3, 13, 3, 23, 3, 47, 3, 59, 3, 53, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 18 => #[3, 5, 3, 5, 3, 0, 3, 89, 3, 61, 3, 11, 3, 23, 3, 0, 3, 0, 3, 11, 3, 5, 3, 5, 3][j]?.getD 0
  | 19 => #[7, 3, 7, 3, 7, 3, 223, 3, 11, 3, 0, 3, 13, 3, 23, 3, 5, 3, 5, 3, 13, 3, 11, 3, 613][j]?.getD 0
  | 20 => #[0, 3, 0, 3, 11, 3, 17, 3, 47, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 0, 3, 107, 3, 0][j]?.getD 0
  | 21 => #[3, 397, 3, 281, 3, 0, 3, 11, 3, 0, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 11, 3, 0, 3][j]?.getD 0
  | 22 => #[1531, 3, 419, 3, 11, 3, 5, 3, 5, 3, 11, 3, 23, 3, 677, 3, 43, 3, 11, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 23 => #[3, 5, 3, 5, 3, 19, 3, 11, 3, 0, 3, 17, 3, 23, 3, 0, 3, 1433, 3, 19, 3, 5, 3, 5, 3][j]?.getD 0
  | 24 => #[7, 3, 7, 3, 7, 3, 19, 3, 463, 3, 11, 3, 0, 3, 23, 3, 5, 3, 5, 3, 23, 3, 61, 3, 0][j]?.getD 0
  | 25 => #[5, 3, 5, 3, 5, 3, 47, 3, 0, 3, 373, 3, 59, 3, 43, 3, 19, 3, 0, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 26 => #[3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 0, 3, 47, 3, 5, 3, 5, 3, 5, 3, 673, 3, 0, 3][j]?.getD 0
  | 27 => #[0, 3, 601, 3, 0, 3, 379, 3, 29, 3, 5, 3, 5, 3, 5, 3, 53, 3, 19, 3, 0, 3, 17, 3, 139][j]?.getD 0
  | 28 => #[3, 79, 3, 569, 3, 5, 3, 5, 3, 5, 3, 0, 3, 1117, 3, 7, 3, 7, 3, 7, 3, 0, 3, 71, 3][j]?.getD 0
  | 29 => #[5, 3, 5, 3, 5, 3, 19, 3, 0, 3, 911, 3, 17, 3, 107, 3, 0, 3, 37, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 30 => #[5, 3, 5, 3, 5, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 11, 3, 0, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 31 => #[3, 139, 3, 13, 3, 11, 3, 13, 3, 0, 3, 13, 3, 11, 3, 5, 3, 5, 3, 5, 3, 0, 3, 599, 3][j]?.getD 0
  | 32 => #[109, 3, 11, 3, 0, 3, 199, 3, 353, 3, 5, 3, 5, 3, 5, 3, 11, 3, 0, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 33 => #[3, 0, 3, 0, 3, 5, 3, 5, 3, 5, 3, 0, 3, 11, 3, 0, 3, 13, 3, 103, 3, 13, 3, 109, 3][j]?.getD 0
  | 34 => #[5, 3, 5, 3, 5, 3, 37, 3, 1427, 3, 0, 3, 47, 3, 109, 3, 11, 3, 229, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 35 => #[5, 3, 5, 3, 5, 3, 31, 3, 19, 3, 7, 3, 7, 3, 7, 3, 487, 3, 977, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 36 => #[3, 11, 3, 0, 3, 107, 3, 0, 3, 11, 3, 131, 3, 0, 3, 5, 3, 5, 3, 5, 3, 19, 3, 11, 3][j]?.getD 0
  | 37 => #[0, 3, 17, 3, 0, 3, 31, 3, 173, 3, 5, 3, 5, 3, 5, 3, 71, 3, 0, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 38 => #[3, 11, 3, 131, 3, 5, 3, 5, 3, 5, 3, 457, 3, 47, 3, 11, 3, 17, 3, 31, 3, 149, 3, 11, 3][j]?.getD 0
  | 39 => #[5, 3, 5, 3, 5, 3, 31, 3, 0, 3, 19, 3, 11, 3, 29, 3, 0, 3, 0, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 40 => #[7, 3, 7, 3, 7, 3, 43, 3, 11, 3, 0, 3, 23, 3, 13, 3, 5, 3, 5, 3, 0, 3, 11, 3, 17][j]?.getD 0
  | 41 => #[3, 13, 3, 179, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 0, 3, 0, 3, 11, 3, 47, 3, 557, 3][j]?.getD 0
  | 42 => #[11, 3, 19, 3, 0, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 0, 3, 43, 3, 17, 3, 11, 3, 13][j]?.getD 0
  | 43 => #[3, 5, 3, 5, 3, 0, 3, 13, 3, 0, 3, 11, 3, 37, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3][j]?.getD 0
  | 44 => #[11, 3, 0, 3, 17, 3, 29, 3, 11, 3, 17, 3, 0, 3, 557, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 45 => #[7, 3, 7, 3, 7, 3, 67, 3, 149, 3, 11, 3, 23, 3, 17, 3, 5, 3, 5, 3, 17, 3, 47, 3, 0][j]?.getD 0
  | 46 => #[3, 163, 3, 0, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 277, 3, 0, 3, 0, 3, 11, 3, 163, 3][j]?.getD 0
  | 47 => #[71, 3, 643, 3, 11, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 0, 3, 11, 3, 23, 3, 67, 3, 0][j]?.getD 0
  | 48 => #[3, 5, 3, 5, 3, 0, 3, 11, 3, 0, 3, 0, 3, 233, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3][j]?.getD 0
  | 49 => #[17, 3, 0, 3, 11, 3, 0, 3, 0, 3, 11, 3, 0, 3, 449, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 50 => #[13, 3, 353, 3, 17, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 41, 3, 23, 3, 0][j]?.getD 0
  | 51 => #[3, 53, 3, 0, 3, 19, 3, 79, 3, 107, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 709, 3, 13, 3][j]?.getD 0
  | 52 => #[17, 3, 13, 3, 103, 3, 5, 3, 5, 3, 13, 3, 53, 3, 199, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 53 => #[3, 5, 3, 5, 3, 23, 3, 19, 3, 17, 3, 1069, 3, 1123, 3, 17, 3, 127, 3, 29, 3, 5, 3, 5, 3][j]?.getD 0
  | 54 => #[7, 3, 7, 3, 7, 3, 23, 3, 13, 3, 383, 3, 13, 3, 181, 3, 5, 3, 5, 3, 13, 3, 0, 3, 17][j]?.getD 0
  | 55 => #[5, 3, 5, 3, 5, 3, 13, 3, 0, 3, 13, 3, 439, 3, 59, 3, 11, 3, 19, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 56 => #[3, 347, 3, 61, 3, 7, 3, 7, 3, 7, 3, 17, 3, 11, 3, 5, 3, 5, 3, 5, 3, 0, 3, 0, 3][j]?.getD 0
  | 57 => #[0, 3, 11, 3, 13, 3, 19, 3, 13, 3, 5, 3, 5, 3, 5, 3, 11, 3, 1201, 3, 13, 3, 31, 3, 11][j]?.getD 0
  | 58 => #[3, 17, 3, 0, 3, 5, 3, 5, 3, 5, 3, 67, 3, 11, 3, 7, 3, 7, 3, 7, 3, 0, 3, 151, 3][j]?.getD 0
  | 59 => #[5, 3, 5, 3, 5, 3, 1721, 3, 19, 3, 83, 3, 0, 3, 13, 3, 11, 3, 13, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 60 => #[5, 3, 5, 3, 5, 3, 0, 3, 0, 3, 0, 3, 11, 3, 0, 3, 271, 3, 0, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 61 => #[3, 11, 3, 1019, 3, 7, 3, 7, 3, 7, 3, 29, 3, 691, 3, 5, 3, 5, 3, 5, 3, 421, 3, 11, 3][j]?.getD 0
  | 62 => #[41, 3, 311, 3, 43, 3, 0, 3, 379, 3, 5, 3, 5, 3, 5, 3, 17, 3, 0, 3, 29, 3, 79, 3, 29][j]?.getD 0
  | 63 => #[3, 11, 3, 0, 3, 5, 3, 5, 3, 5, 3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 53, 3, 11, 3][j]?.getD 0
  | 64 => #[5, 3, 5, 3, 5, 3, 17, 3, 29, 3, 0, 3, 11, 3, 0, 3, 0, 3, 0, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 65 => #[5, 3, 5, 3, 5, 3, 0, 3, 59, 3, 7, 3, 7, 3, 7, 3, 17, 3, 0, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 66 => #[3, 0, 3, 13, 3, 109, 3, 13, 3, 0, 3, 13, 3, 61, 3, 5, 3, 5, 3, 5, 3, 109, 3, 19, 3][j]?.getD 0
  | 67 => #[197, 3, 0, 3, 0, 3, 17, 3, 283, 3, 5, 3, 5, 3, 5, 3, 113, 3, 307, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 68 => #[3, 89, 3, 109, 3, 5, 3, 5, 3, 5, 3, 19, 3, 13, 3, 0, 3, 13, 3, 37, 3, 13, 3, 0, 3][j]?.getD 0
  | 69 => #[5, 3, 5, 3, 5, 3, 0, 3, 0, 3, 73, 3, 19, 3, 0, 3, 0, 3, 0, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 70 => #[7, 3, 7, 3, 7, 3, 0, 3, 31, 3, 467, 3, 0, 3, 13, 3, 5, 3, 5, 3, 31, 3, 13, 3, 23][j]?.getD 0
  | 71 => #[3, 13, 3, 0, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3, 101, 3, 0, 3, 0, 3, 43, 3, 0, 3][j]?.getD 0
  | 72 => #[29, 3, 229, 3, 29, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7, 3, 0, 3, 0, 3, 31, 3, 0, 3, 13][j]?.getD 0
  | 73 => #[3, 5, 3, 5, 3, 61, 3, 13, 3, 0, 3, 13, 3, 29, 3, 7, 3, 7, 3, 7, 3, 5, 3, 5, 3][j]?.getD 0
  | 74 => #[131, 3, 0, 3, 0, 3, 0, 3, 23, 3, 47, 3, 37, 3, 163, 3, 5, 3, 5, 3, 7, 3, 7, 3, 7][j]?.getD 0
  | 75 => #[5, 3, 5, 3, 5, 3, 13, 3, 31, 3, 13, 3, 0, 3, 0, 3, 0, 3, 1213, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | 76 => #[3, 0, 3, 0, 3, 7, 3, 7, 3, 7, 3, 0, 3, 0, 3, 5, 3, 5, 3, 5, 3, 197, 3, 0, 3][j]?.getD 0
  | 77 => #[0, 3, 0, 3, 13, 3, 0, 3, 13, 3, 5, 3, 5, 3, 5, 3, 13, 3, 0, 3, 13, 3, 0, 3, 487][j]?.getD 0
  | 78 => #[3, 0, 3, 149, 3, 5, 3, 5, 3, 5, 3, 0, 3, 37, 3, 7, 3, 7, 3, 7, 3, 67, 3, 0, 3][j]?.getD 0
  | 79 => #[5, 3, 5, 3, 5, 3, 37, 3, 31, 3, 17, 3, 0, 3, 13, 3, 89, 3, 13, 3, 5, 3, 5, 3, 5][j]?.getD 0
  | _ => 0

private def gridValue (i : Nat) : Nat := base (i/125) (i/5%25 + 1) (i%5)
private def kept (i : Nat) : Bool :=
  let p := gridValue i
  let d := divisorAt i
  decide (18128 < p ∧ p ≠ 26407 ∧ p ≠ 53791 ∧ ¬(1 < d ∧ d < p ∧ p % d = 0))

private def block (r : Nat) : List Nat :=
  let ix := (List.range 25).map (fun i => 25*r+i)
  (ix.filter kept).map gridValue

def grid : List Nat := (List.range 80).flatMap block

private theorem flatten_sum (rs : List Nat) :
    ((rs.flatMap block).map price).sum = (rs.map (fun i => ((block i).map price).sum)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem block_0 : ((block 0).map price).sum = 22118 := by decide +kernel
private theorem block_1 : ((block 1).map price).sum = 25308466 := by decide +kernel
private theorem block_2 : ((block 2).map price).sum = 1729063 := by decide +kernel
private theorem block_3 : ((block 3).map price).sum = 11213080 := by decide +kernel
private theorem block_4 : ((block 4).map price).sum = 11632 := by decide +kernel
private theorem block_5 : ((block 5).map price).sum = 0 := by decide +kernel
private theorem block_6 : ((block 6).map price).sum = 6523970 := by decide +kernel
private theorem block_7 : ((block 7).map price).sum = 446 := by decide +kernel
private theorem block_8 : ((block 8).map price).sum = 4 := by decide +kernel
private theorem block_9 : ((block 9).map price).sum = 2 := by decide +kernel
private theorem block_10 : ((block 10).map price).sum = 1962650 := by decide +kernel
private theorem block_11 : ((block 11).map price).sum = 14433 := by decide +kernel
private theorem block_12 : ((block 12).map price).sum = 13 := by decide +kernel
private theorem block_13 : ((block 13).map price).sum = 58 := by decide +kernel
private theorem block_14 : ((block 14).map price).sum = 2 := by decide +kernel
private theorem block_15 : ((block 15).map price).sum = 7 := by decide +kernel
private theorem block_16 : ((block 16).map price).sum = 14311 := by decide +kernel
private theorem block_17 : ((block 17).map price).sum = 0 := by decide +kernel
private theorem block_18 : ((block 18).map price).sum = 5676 := by decide +kernel
private theorem block_19 : ((block 19).map price).sum = 71 := by decide +kernel
private theorem block_20 : ((block 20).map price).sum = 5914643 := by decide +kernel
private theorem block_21 : ((block 21).map price).sum = 1460500 := by decide +kernel
private theorem block_22 : ((block 22).map price).sum = 0 := by decide +kernel
private theorem block_23 : ((block 23).map price).sum = 467 := by decide +kernel
private theorem block_24 : ((block 24).map price).sum = 2 := by decide +kernel
private theorem block_25 : ((block 25).map price).sum = 3 := by decide +kernel
private theorem block_26 : ((block 26).map price).sum = 225 := by decide +kernel
private theorem block_27 : ((block 27).map price).sum = 244 := by decide +kernel
private theorem block_28 : ((block 28).map price).sum = 2 := by decide +kernel
private theorem block_29 : ((block 29).map price).sum = 2 := by decide +kernel
private theorem block_30 : ((block 30).map price).sum = 2788 := by decide +kernel
private theorem block_31 : ((block 31).map price).sum = 12 := by decide +kernel
private theorem block_32 : ((block 32).map price).sum = 2 := by decide +kernel
private theorem block_33 : ((block 33).map price).sum = 4 := by decide +kernel
private theorem block_34 : ((block 34).map price).sum = 1 := by decide +kernel
private theorem block_35 : ((block 35).map price).sum = 0 := by decide +kernel
private theorem block_36 : ((block 36).map price).sum = 3 := by decide +kernel
private theorem block_37 : ((block 37).map price).sum = 94 := by decide +kernel
private theorem block_38 : ((block 38).map price).sum = 0 := by decide +kernel
private theorem block_39 : ((block 39).map price).sum = 3 := by decide +kernel
private theorem block_40 : ((block 40).map price).sum = 28168 := by decide +kernel
private theorem block_41 : ((block 41).map price).sum = 354 := by decide +kernel
private theorem block_42 : ((block 42).map price).sum = 2 := by decide +kernel
private theorem block_43 : ((block 43).map price).sum = 3 := by decide +kernel
private theorem block_44 : ((block 44).map price).sum = 2 := by decide +kernel
private theorem block_45 : ((block 45).map price).sum = 1 := by decide +kernel
private theorem block_46 : ((block 46).map price).sum = 3 := by decide +kernel
private theorem block_47 : ((block 47).map price).sum = 2 := by decide +kernel
private theorem block_48 : ((block 48).map price).sum = 3 := by decide +kernel
private theorem block_49 : ((block 49).map price).sum = 4 := by decide +kernel
private theorem block_50 : ((block 50).map price).sum = 445 := by decide +kernel
private theorem block_51 : ((block 51).map price).sum = 1 := by decide +kernel
private theorem block_52 : ((block 52).map price).sum = 2 := by decide +kernel
private theorem block_53 : ((block 53).map price).sum = 0 := by decide +kernel
private theorem block_54 : ((block 54).map price).sum = 1 := by decide +kernel
private theorem block_55 : ((block 55).map price).sum = 1 := by decide +kernel
private theorem block_56 : ((block 56).map price).sum = 2 := by decide +kernel
private theorem block_57 : ((block 57).map price).sum = 1 := by decide +kernel
private theorem block_58 : ((block 58).map price).sum = 2 := by decide +kernel
private theorem block_59 : ((block 59).map price).sum = 1 := by decide +kernel
private theorem block_60 : ((block 60).map price).sum = 12 := by decide +kernel
private theorem block_61 : ((block 61).map price).sum = 0 := by decide +kernel
private theorem block_62 : ((block 62).map price).sum = 2 := by decide +kernel
private theorem block_63 : ((block 63).map price).sum = 3 := by decide +kernel
private theorem block_64 : ((block 64).map price).sum = 4 := by decide +kernel
private theorem block_65 : ((block 65).map price).sum = 2 := by decide +kernel
private theorem block_66 : ((block 66).map price).sum = 2 := by decide +kernel
private theorem block_67 : ((block 67).map price).sum = 2 := by decide +kernel
private theorem block_68 : ((block 68).map price).sum = 2 := by decide +kernel
private theorem block_69 : ((block 69).map price).sum = 5 := by decide +kernel
private theorem block_70 : ((block 70).map price).sum = 2 := by decide +kernel
private theorem block_71 : ((block 71).map price).sum = 4 := by decide +kernel
private theorem block_72 : ((block 72).map price).sum = 3 := by decide +kernel
private theorem block_73 : ((block 73).map price).sum = 1 := by decide +kernel
private theorem block_74 : ((block 74).map price).sum = 3 := by decide +kernel
private theorem block_75 : ((block 75).map price).sum = 3 := by decide +kernel
private theorem block_76 : ((block 76).map price).sum = 5 := by decide +kernel
private theorem block_77 : ((block 77).map price).sum = 5 := by decide +kernel
private theorem block_78 : ((block 78).map price).sum = 3 := by decide +kernel
private theorem block_79 : ((block 79).map price).sum = 1 := by decide +kernel

theorem grid_total : (grid.map price).sum = 54214059 := by
  rw [grid, flatten_sum]
  change ([((block 0).map price).sum, ((block 1).map price).sum, ((block 2).map price).sum, ((block 3).map price).sum, ((block 4).map price).sum, ((block 5).map price).sum, ((block 6).map price).sum, ((block 7).map price).sum, ((block 8).map price).sum, ((block 9).map price).sum, ((block 10).map price).sum, ((block 11).map price).sum, ((block 12).map price).sum, ((block 13).map price).sum, ((block 14).map price).sum, ((block 15).map price).sum, ((block 16).map price).sum, ((block 17).map price).sum, ((block 18).map price).sum, ((block 19).map price).sum, ((block 20).map price).sum, ((block 21).map price).sum, ((block 22).map price).sum, ((block 23).map price).sum, ((block 24).map price).sum, ((block 25).map price).sum, ((block 26).map price).sum, ((block 27).map price).sum, ((block 28).map price).sum, ((block 29).map price).sum, ((block 30).map price).sum, ((block 31).map price).sum, ((block 32).map price).sum, ((block 33).map price).sum, ((block 34).map price).sum, ((block 35).map price).sum, ((block 36).map price).sum, ((block 37).map price).sum, ((block 38).map price).sum, ((block 39).map price).sum, ((block 40).map price).sum, ((block 41).map price).sum, ((block 42).map price).sum, ((block 43).map price).sum, ((block 44).map price).sum, ((block 45).map price).sum, ((block 46).map price).sum, ((block 47).map price).sum, ((block 48).map price).sum, ((block 49).map price).sum, ((block 50).map price).sum, ((block 51).map price).sum, ((block 52).map price).sum, ((block 53).map price).sum, ((block 54).map price).sum, ((block 55).map price).sum, ((block 56).map price).sum, ((block 57).map price).sum, ((block 58).map price).sum, ((block 59).map price).sum, ((block 60).map price).sum, ((block 61).map price).sum, ((block 62).map price).sum, ((block 63).map price).sum, ((block 64).map price).sum, ((block 65).map price).sum, ((block 66).map price).sum, ((block 67).map price).sum, ((block 68).map price).sum, ((block 69).map price).sum, ((block 70).map price).sum, ((block 71).map price).sum, ((block 72).map price).sum, ((block 73).map price).sum, ((block 74).map price).sum, ((block 75).map price).sum, ((block 76).map price).sum, ((block 77).map price).sum, ((block 78).map price).sum, ((block 79).map price).sum] : List Nat).sum = _
  rw [block_0, block_1, block_2, block_3, block_4, block_5, block_6, block_7, block_8, block_9, block_10, block_11, block_12, block_13, block_14, block_15, block_16, block_17, block_18, block_19, block_20, block_21, block_22, block_23, block_24, block_25, block_26, block_27, block_28, block_29, block_30, block_31, block_32, block_33, block_34, block_35, block_36, block_37, block_38, block_39, block_40, block_41, block_42, block_43, block_44, block_45, block_46, block_47, block_48, block_49, block_50, block_51, block_52, block_53, block_54, block_55, block_56, block_57, block_58, block_59, block_60, block_61, block_62, block_63, block_64, block_65, block_66, block_67, block_68, block_69, block_70, block_71, block_72, block_73, block_74, block_75, block_76, block_77, block_78, block_79]
  decide

theorem base_mem_grid {j b c p : Nat} (hj : j < 16) (hb : 1 ≤ b) (hb' : b ≤ 25)
    (hc : c < 5) (hp : p = base j b c) (hsize : 18128 < p) (hne : p ≠ 26407 ∧ p ≠ 53791)
    (hprime : ∀ d, 1 < d → d < p → p % d ≠ 0) : p ∈ grid := by
  let i := 125*j + 5*(b-1) + c
  have hi : i < 2000 := by dsimp [i]; omega
  have hi0 : i / 125 = j := by dsimp [i]; omega
  have hi1 : i / 5 % 25 + 1 = b := by dsimp [i]; omega
  have hi2 : i % 5 = c := by dsimp [i]; omega
  have hv : gridValue i = p := by simpa only [gridValue, hi0, hi1, hi2] using hp.symm
  unfold grid
  apply List.mem_flatMap.mpr
  refine ⟨i/25, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨?_, ?_⟩, hv⟩⟩
  · apply List.mem_map.mpr
    exact ⟨i%25, List.mem_range.mpr (by omega), by omega⟩
  · unfold kept
    simp only [hv, decide_eq_true_eq]
    refine ⟨hsize, hne.1, hne.2, ?_⟩
    rintro ⟨h1, h2, h3⟩
    exact hprime _ h1 h2 h3

theorem single_budget (p L : Nat) (hp : 1 < p) :
    scale * (coeff p * (L / (p-1))) ≤ (32 * price p) * L := by
  have hp0 : 0 < 32 * (p-1) := by omega
  have round := Nat.le_of_lt (Nat.lt_mul_div_succ (scale * coeff p) hp0)
  change scale * coeff p ≤ 32 * (p-1) * price p at round
  calc
    scale * (coeff p * (L / (p-1))) = (scale * coeff p) * (L / (p-1)) := by ac_rfl
    _ ≤ (32 * (p-1) * price p) * (L / (p-1)) := Nat.mul_le_mul_right _ round
    _ = (32 * price p) * ((p-1) * (L / (p-1))) := by ac_rfl
    _ ≤ (32 * price p) * L := Nat.mul_le_mul_left _ (Nat.mul_div_le L (p-1))

theorem scaled_sum (ps : List Nat) (L : Nat) (hpos : ∀ p ∈ ps, 1 < p) :
    scale * (ps.map (fun p => coeff p * (L/(p-1)))).sum ≤ (32 * (ps.map price).sum) * L := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hs := single_budget p L (hpos p (List.mem_cons_self ..))
    have ht := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul] using Nat.add_le_add hs ht

theorem subset_sum (xs ys : List Nat) (f : Nat → Nat) (nd : xs.Nodup)
    (mem : ∀ p ∈ xs, p ∈ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨np, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp (mem p (List.mem_cons_self ..))
    have ht : ∀ q ∈ xs, q ∈ before ++ after := by
      intro q hq
      have h := mem q (List.mem_cons_of_mem _ hq)
      simp only [List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h | h
      · exact Or.inl h
      · exact False.elim (np (h ▸ hq))
      · exact Or.inr h
    have hs := ih (before ++ after) nd' ht
    simp only [List.map_cons, List.map_append, List.sum_append, List.sum_cons] at hs ⊢
    omega

end Alternative41Seeds
