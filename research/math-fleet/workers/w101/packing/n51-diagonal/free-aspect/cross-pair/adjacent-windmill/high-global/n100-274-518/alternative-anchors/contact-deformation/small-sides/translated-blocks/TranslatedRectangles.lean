module
public import W101Tables

@[expose] public section
namespace W101.TranslatedRectangles
open OblongCertificate W101Shelf OMA.S_mo_314229

def bounded (W H : ℕ) (row : ℕ → Entry 0) (k : ℕ) : Bool :=
  decide ((row k).x + wd k (row k).upright ≤ W ∧
    (row k).y + ht k (row k).upright ≤ H)

def separate (row : ℕ → Entry 0) (k l : ℕ) : Bool :=
  decide (k = l ∨ (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y)

def ofRows (W H : ℕ) (keys : List ℕ) (row : ℕ → Entry 0)
    (hb : keys.all (bounded W H row) = true)
    (hs : keys.all (fun k => keys.all (separate row k)) = true)
    (ha : (∑ k ∈ keys.toFinset, k * (k + 1)) = W * H) :
    Packing keys.toFinset W H where
  x := fun k => (row k).x
  y := fun k => (row k).y
  r := fun k => (row k).upright
  bounds := by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hb k (List.mem_toFinset.mp hk))
  sep := by
    intro k hk l hl hne
    have h := List.all_eq_true.mp hs k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    unfold separate at v
    exact (of_decide_eq_true v).resolve_left hne
  area := ha

namespace W37_3df4f8

def keys : List ℕ := [4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22]

def row : ℕ → Entry 0
  | 4 => ⟨0, 12, 45, true⟩
  | 5 => ⟨0, 12, 50, true⟩
  | 6 => ⟨0, 16, 22, false⟩
  | 7 => ⟨0, 9, 37, true⟩
  | 8 => ⟨0, 0, 37, false⟩
  | 11 => ⟨0, 0, 45, false⟩
  | 13 => ⟨0, 23, 15, false⟩
  | 14 => ⟨0, 23, 0, true⟩
  | 15 => ⟨0, 0, 22, false⟩
  | 16 => ⟨0, 0, 74, false⟩
  | 17 => ⟨0, 0, 56, true⟩
  | 19 => ⟨0, 17, 71, false⟩
  | 20 => ⟨0, 17, 50, true⟩
  | 21 => ⟨0, 16, 28, true⟩
  | 22 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3330 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 37 90 :=
  ofRows 37 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W37_3df4f8

namespace W38_6df4f8

def keys : List ℕ := [4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 19, 20, 22, 23]

def row : ℕ → Entry 0
  | 4 => ⟨0, 12, 47, false⟩
  | 5 => ⟨0, 18, 23, false⟩
  | 6 => ⟨0, 12, 40, true⟩
  | 7 => ⟨0, 31, 82, true⟩
  | 8 => ⟨0, 22, 82, false⟩
  | 11 => ⟨0, 0, 40, false⟩
  | 13 => ⟨0, 24, 15, false⟩
  | 14 => ⟨0, 24, 0, true⟩
  | 15 => ⟨0, 22, 67, false⟩
  | 16 => ⟨0, 0, 51, false⟩
  | 17 => ⟨0, 0, 23, false⟩
  | 19 => ⟨0, 18, 28, false⟩
  | 20 => ⟨0, 17, 47, false⟩
  | 22 => ⟨0, 0, 67, true⟩
  | 23 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3420 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 38 90 :=
  ofRows 38 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W38_6df4f8

namespace W39_18e7af8

def keys : List ℕ := [4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 18, 19, 20, 24, 25]

def row : ℕ → Entry 0
  | 4 => ⟨0, 20, 60, true⟩
  | 5 => ⟨0, 26, 26, true⟩
  | 6 => ⟨0, 20, 25, true⟩
  | 7 => ⟨0, 31, 35, false⟩
  | 8 => ⟨0, 31, 26, true⟩
  | 10 => ⟨0, 20, 32, false⟩
  | 12 => ⟨0, 26, 14, false⟩
  | 13 => ⟨0, 26, 0, true⟩
  | 14 => ⟨0, 24, 76, false⟩
  | 15 => ⟨0, 24, 60, true⟩
  | 18 => ⟨0, 20, 42, false⟩
  | 19 => ⟨0, 0, 46, false⟩
  | 20 => ⟨0, 0, 25, true⟩
  | 24 => ⟨0, 0, 65, true⟩
  | 25 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3510 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 39 90 :=
  ofRows 39 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W39_18e7af8

namespace W41_d79f58

def keys : List ℕ := [4, 5, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 23, 24]

def row : ℕ → Entry 0
  | 4 => ⟨0, 14, 34, false⟩
  | 5 => ⟨0, 12, 66, false⟩
  | 7 => ⟨0, 12, 58, true⟩
  | 9 => ⟨0, 14, 25, false⟩
  | 10 => ⟨0, 31, 55, true⟩
  | 11 => ⟨0, 19, 55, false⟩
  | 12 => ⟨0, 0, 58, true⟩
  | 13 => ⟨0, 0, 25, false⟩
  | 16 => ⟨0, 24, 18, false⟩
  | 17 => ⟨0, 24, 0, true⟩
  | 18 => ⟨0, 0, 71, true⟩
  | 19 => ⟨0, 0, 38, true⟩
  | 21 => ⟨0, 19, 34, false⟩
  | 23 => ⟨0, 18, 66, true⟩
  | 24 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3690 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 41 90 :=
  ofRows 41 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W41_d79f58

namespace W42_bdea68

def keys : List ℕ := [4, 6, 7, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24]

def row : ℕ → Entry 0
  | 4 => ⟨0, 22, 46, false⟩
  | 6 => ⟨0, 8, 39, true⟩
  | 7 => ⟨0, 0, 39, false⟩
  | 10 => ⟨0, 14, 24, false⟩
  | 12 => ⟨0, 14, 34, false⟩
  | 14 => ⟨0, 0, 24, true⟩
  | 15 => ⟨0, 27, 34, true⟩
  | 16 => ⟨0, 25, 18, false⟩
  | 17 => ⟨0, 25, 0, true⟩
  | 19 => ⟨0, 22, 71, false⟩
  | 20 => ⟨0, 22, 50, true⟩
  | 21 => ⟨0, 0, 69, false⟩
  | 22 => ⟨0, 0, 46, true⟩
  | 24 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3780 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 42 90 :=
  ofRows 42 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W42_bdea68

namespace W43_1779170

def keys : List ℕ := [5, 6, 7, 9, 13, 16, 17, 18, 19, 21, 22, 23, 25]

def row : ℕ → Entry 0
  | 5 => ⟨0, 23, 66, false⟩
  | 6 => ⟨0, 16, 36, true⟩
  | 7 => ⟨0, 22, 58, true⟩
  | 9 => ⟨0, 16, 26, true⟩
  | 13 => ⟨0, 29, 58, false⟩
  | 16 => ⟨0, 0, 26, true⟩
  | 17 => ⟨0, 25, 19, false⟩
  | 18 => ⟨0, 25, 0, true⟩
  | 19 => ⟨0, 23, 71, false⟩
  | 21 => ⟨0, 22, 36, true⟩
  | 22 => ⟨0, 0, 43, true⟩
  | 23 => ⟨0, 0, 66, true⟩
  | 25 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3870 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 43 90 :=
  ofRows 43 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W43_1779170

namespace W43_2cee128

def keys : List ℕ := [4, 6, 9, 14, 15, 16, 18, 19, 20, 23, 24, 26]

def row : ℕ → Entry 0
  | 4 => ⟨0, 25, 66, true⟩
  | 6 => ⟨0, 20, 26, false⟩
  | 9 => ⟨0, 20, 56, true⟩
  | 14 => ⟨0, 29, 56, true⟩
  | 15 => ⟨0, 27, 17, false⟩
  | 16 => ⟨0, 27, 0, true⟩
  | 18 => ⟨0, 25, 71, true⟩
  | 19 => ⟨0, 0, 47, false⟩
  | 20 => ⟨0, 0, 26, true⟩
  | 23 => ⟨0, 20, 32, true⟩
  | 24 => ⟨0, 0, 66, false⟩
  | 26 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3870 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 43 90 :=
  ofRows 43 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W43_2cee128

namespace W43_585cfd8

def keys : List ℕ := [4, 5, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 24, 25, 27]

def row : ℕ → Entry 0
  | 4 => ⟨0, 22, 28, false⟩
  | 5 => ⟨0, 24, 39, false⟩
  | 7 => ⟨0, 22, 32, false⟩
  | 8 => ⟨0, 35, 81, true⟩
  | 9 => ⟨0, 25, 81, false⟩
  | 10 => ⟨0, 12, 28, true⟩
  | 11 => ⟨0, 0, 28, false⟩
  | 12 => ⟨0, 30, 32, false⟩
  | 15 => ⟨0, 27, 17, false⟩
  | 16 => ⟨0, 27, 0, true⟩
  | 17 => ⟨0, 25, 64, false⟩
  | 19 => ⟨0, 24, 44, true⟩
  | 24 => ⟨0, 0, 39, true⟩
  | 25 => ⟨0, 0, 64, true⟩
  | 27 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3870 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 43 90 :=
  ofRows 43 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W43_585cfd8

namespace W43_583d7e8

def keys : List ℕ := [4, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 24, 25, 27]

def row : ℕ → Entry 0
  | 4 => ⟨0, 22, 28, false⟩
  | 6 => ⟨0, 24, 39, true⟩
  | 7 => ⟨0, 22, 32, false⟩
  | 8 => ⟨0, 35, 81, true⟩
  | 9 => ⟨0, 25, 81, false⟩
  | 10 => ⟨0, 12, 28, true⟩
  | 11 => ⟨0, 0, 28, false⟩
  | 13 => ⟨0, 30, 32, true⟩
  | 15 => ⟨0, 27, 17, false⟩
  | 16 => ⟨0, 27, 0, true⟩
  | 17 => ⟨0, 25, 64, false⟩
  | 18 => ⟨0, 24, 46, false⟩
  | 24 => ⟨0, 0, 39, true⟩
  | 25 => ⟨0, 0, 64, true⟩
  | 27 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3870 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 43 90 :=
  ofRows 43 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W43_583d7e8

namespace W43_c42fe58

def keys : List ℕ := [4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 18, 23, 27, 28]

def row : ℕ → Entry 0
  | 4 => ⟨0, 22, 56, false⟩
  | 5 => ⟨0, 24, 67, false⟩
  | 7 => ⟨0, 22, 60, false⟩
  | 10 => ⟨0, 12, 56, true⟩
  | 11 => ⟨0, 0, 56, false⟩
  | 12 => ⟨0, 30, 60, false⟩
  | 13 => ⟨0, 29, 15, false⟩
  | 14 => ⟨0, 29, 0, true⟩
  | 15 => ⟨0, 27, 45, false⟩
  | 16 => ⟨0, 27, 28, true⟩
  | 18 => ⟨0, 24, 72, false⟩
  | 23 => ⟨0, 0, 67, false⟩
  | 27 => ⟨0, 0, 28, true⟩
  | 28 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3870 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 43 90 :=
  ofRows 43 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W43_c42fe58

namespace W44_17e88f8

def keys : List ℕ := [4, 5, 6, 7, 8, 12, 16, 18, 19, 20, 21, 22, 23, 25]

def row : ℕ → Entry 0
  | 4 => ⟨0, 19, 48, false⟩
  | 5 => ⟨0, 26, 19, true⟩
  | 6 => ⟨0, 24, 25, false⟩
  | 7 => ⟨0, 36, 61, false⟩
  | 8 => ⟨0, 36, 52, true⟩
  | 12 => ⟨0, 31, 19, false⟩
  | 16 => ⟨0, 19, 52, false⟩
  | 18 => ⟨0, 26, 0, true⟩
  | 19 => ⟨0, 0, 48, true⟩
  | 20 => ⟨0, 24, 31, true⟩
  | 21 => ⟨0, 23, 68, true⟩
  | 22 => ⟨0, 0, 68, false⟩
  | 23 => ⟨0, 0, 25, false⟩
  | 25 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3960 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 44 90 :=
  ofRows 44 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W44_17e88f8

namespace W44_2b789b0

def keys : List ℕ := [5, 6, 8, 9, 12, 16, 17, 18, 19, 21, 22, 24, 26]

def row : ℕ → Entry 0
  | 5 => ⟨0, 38, 63, false⟩
  | 6 => ⟨0, 38, 56, true⟩
  | 8 => ⟨0, 16, 36, false⟩
  | 9 => ⟨0, 16, 27, false⟩
  | 12 => ⟨0, 25, 56, false⟩
  | 16 => ⟨0, 0, 27, true⟩
  | 17 => ⟨0, 26, 19, false⟩
  | 18 => ⟨0, 26, 0, true⟩
  | 19 => ⟨0, 25, 36, true⟩
  | 21 => ⟨0, 23, 68, true⟩
  | 22 => ⟨0, 0, 68, false⟩
  | 24 => ⟨0, 0, 44, false⟩
  | 26 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3960 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 44 90 :=
  ofRows 44 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W44_2b789b0

namespace W44_2cfa150

def keys : List ℕ := [5, 7, 9, 14, 16, 17, 18, 19, 20, 23, 24, 26]

def row : ℕ → Entry 0
  | 5 => ⟨0, 25, 66, true⟩
  | 7 => ⟨0, 20, 26, true⟩
  | 9 => ⟨0, 20, 57, false⟩
  | 14 => ⟨0, 30, 57, true⟩
  | 16 => ⟨0, 27, 18, false⟩
  | 17 => ⟨0, 27, 0, true⟩
  | 18 => ⟨0, 25, 72, false⟩
  | 19 => ⟨0, 0, 47, false⟩
  | 20 => ⟨0, 0, 26, true⟩
  | 23 => ⟨0, 20, 34, false⟩
  | 24 => ⟨0, 0, 66, false⟩
  | 26 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 3960 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 44 90 :=
  ofRows 44 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W44_2cfa150

namespace W45_17c3ff0

def keys : List ℕ := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 25]

def row : ℕ → Entry 0
  | 5 => ⟨0, 40, 32, true⟩
  | 6 => ⟨0, 33, 32, false⟩
  | 7 => ⟨0, 25, 19, false⟩
  | 8 => ⟨0, 22, 62, false⟩
  | 9 => ⟨0, 21, 81, false⟩
  | 10 => ⟨0, 21, 70, true⟩
  | 11 => ⟨0, 22, 26, true⟩
  | 12 => ⟨0, 33, 19, true⟩
  | 13 => ⟨0, 31, 77, false⟩
  | 14 => ⟨0, 31, 62, true⟩
  | 19 => ⟨0, 25, 0, false⟩
  | 20 => ⟨0, 0, 70, false⟩
  | 21 => ⟨0, 0, 49, false⟩
  | 22 => ⟨0, 0, 26, true⟩
  | 23 => ⟨0, 22, 38, true⟩
  | 25 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 4050 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 45 90 :=
  ofRows 45 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W45_17c3ff0

namespace W45_46bbb78

def keys : List ℕ := [4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 17, 18, 20, 22, 23, 27]

def row : ℕ → Entry 0
  | 4 => ⟨0, 19, 72, true⟩
  | 5 => ⟨0, 30, 48, true⟩
  | 6 => ⟨0, 23, 48, false⟩
  | 7 => ⟨0, 20, 27, false⟩
  | 9 => ⟨0, 35, 45, false⟩
  | 10 => ⟨0, 35, 34, true⟩
  | 12 => ⟨0, 33, 77, true⟩
  | 13 => ⟨0, 19, 77, false⟩
  | 14 => ⟨0, 20, 34, false⟩
  | 16 => ⟨0, 28, 18, false⟩
  | 17 => ⟨0, 28, 0, true⟩
  | 18 => ⟨0, 0, 72, false⟩
  | 20 => ⟨0, 0, 27, true⟩
  | 22 => ⟨0, 23, 54, true⟩
  | 23 => ⟨0, 0, 48, true⟩
  | 27 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

/-- A rectangle covering 4050 cells with the indicated distinct oblongs. -/
def packing : Packing keys.toFinset 45 90 :=
  ofRows 45 90 keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

end W45_46bbb78

end W101.TranslatedRectangles

#print axioms W101.TranslatedRectangles.W37_3df4f8.packing
#print axioms W101.TranslatedRectangles.W38_6df4f8.packing
#print axioms W101.TranslatedRectangles.W39_18e7af8.packing
#print axioms W101.TranslatedRectangles.W41_d79f58.packing
#print axioms W101.TranslatedRectangles.W42_bdea68.packing
#print axioms W101.TranslatedRectangles.W43_1779170.packing
#print axioms W101.TranslatedRectangles.W43_2cee128.packing
#print axioms W101.TranslatedRectangles.W43_585cfd8.packing
#print axioms W101.TranslatedRectangles.W43_583d7e8.packing
#print axioms W101.TranslatedRectangles.W43_c42fe58.packing
#print axioms W101.TranslatedRectangles.W44_17e88f8.packing
#print axioms W101.TranslatedRectangles.W44_2b789b0.packing
#print axioms W101.TranslatedRectangles.W44_2cfa150.packing
#print axioms W101.TranslatedRectangles.W45_17c3ff0.packing
#print axioms W101.TranslatedRectangles.W45_46bbb78.packing
