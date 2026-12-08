prelude
import Support26407PackingStream

namespace Support26407PackingPriceY2
open Support26407PackingPrices Support26407PackingStream
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def b0 : List Nat := [11692855586, 222945802, 7131329924, 1403211041, 14882681344, 8648710, 5633598677, 1087474]
private def b1 : List Nat := [726984632, 3347605, 70972904, 1, 21521, 23, 4, 1]
private def b2 : List Nat := [673702783, 856878245, 168811, 686, 28187604, 5410, 2164, 1]
private def b3 : List Nat := [1085, 1, 8, 1, 2, 1, 1, 1]
private def b4 : List Nat := [90870116, 105, 1903, 1, 282257, 218, 1, 1]
private def b5 : List Nat := [15, 4, 1, 1, 1, 1, 1, 1]
private def b6 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1]
private def b7 : List Nat := [6918772, 557929, 1, 1, 1, 3, 10, 1]
private def b8 : List Nat := [1084, 20, 1, 1, 1, 1, 1, 1]
private def b9 : List Nat := [12, 1, 1, 1, 1, 1, 1, 1]
private def b10 : List Nat := [3, 10, 1, 1, 1, 1, 1, 1]
private def b11 : List Nat := [363488046, 15, 2493890, 1, 12, 1, 337, 1]
private def b12 : List Nat := [2, 1, 1, 1, 1, 1, 1, 1]
private def b13 : List Nat := [175, 1, 1, 1, 1, 1, 1, 1]
private def b14 : List Nat := [113, 1, 2, 1, 1, 1, 1, 1]
private def b15 : List Nat := [11692855586, 222945802, 7131329924, 1403211041, 726984632, 3347605, 70972904, 1]
private def b16 : List Nat := [673702783, 856878245, 168811, 686, 1085, 1, 8, 1]
private def b17 : List Nat := [90870116, 105, 1903, 1, 15, 4, 1, 1]
private def b18 : List Nat := [9245520610, 42573430, 8393, 1, 14, 1, 1, 1]
private def b19 : List Nat := [15497, 4, 1, 1, 1, 1, 1, 1]
private def b20 : List Nat := [139, 1, 1, 1, 1, 1, 1, 1]
private def b21 : List Nat := [363488046, 15, 2493890, 1, 2, 1, 1, 1]
private def b22 : List Nat := [4, 1, 1, 1, 1, 1, 1, 1]
private def b23 : List Nat := [6918772, 557929, 1, 1, 1084, 20, 1, 1]
private def b24 : List Nat := [11692854375, 7131329924, 14882681344, 5633598677, 726984632, 70972904, 21521, 4]
private def b25 : List Nat := [673702783, 168811, 28187604, 2164, 1085, 8, 2, 1]
private def b26 : List Nat := [90870112, 1903, 282150, 1, 15, 1, 1, 1]
private def b27 : List Nat := [445981774, 2074, 346250, 27, 1, 1, 6, 1]
private def b28 : List Nat := [1, 6, 1, 1, 1, 1, 1, 1]
private def b29 : List Nat := [1, 4, 1, 1, 1, 1, 1, 1]
private def b30 : List Nat := [363488046, 2493881, 12, 337, 2, 1, 1, 1]
private def b31 : List Nat := [113, 2, 1, 1, 1, 1, 1, 1]
private def b32 : List Nat := [6918772, 1, 1, 10, 1084, 1, 1, 1]
private def b33 : List Nat := [3, 1, 1, 1, 1, 1, 1, 1]
private def b34 : List Nat := [55, 3, 1, 1, 1, 1, 1, 1]
private def b35 : List Nat := [11692854375, 7131329924, 726984632, 70972904, 673702783, 168811, 1085, 8]
private def b36 : List Nat := [90870112, 1903, 15, 1, 1, 1, 1, 1]
private def b37 : List Nat := [9245520610, 8393, 14, 1, 15497, 1, 1, 1]
private def b38 : List Nat := [445981774, 2074, 1, 1, 1, 6, 1, 1]
private def b39 : List Nat := [34, 1, 1, 1, 1, 1, 1, 1]
private def b40 : List Nat := [363488046, 2493881, 2, 1, 175, 1, 1, 1]
private def b41 : List Nat := [601486890, 2554279844, 726984632, 70972904, 673702783, 168811, 1085, 8]
private def b42 : List Nat := [6918772, 1, 1084, 1, 12, 1, 1, 1]
private def b43 : List Nat := [5550187, 8393, 14, 1, 15497, 1, 1, 1]
private def b44 : List Nat := [446843291, 27214, 8236, 10, 1374982, 1, 1, 1]
private def b45 : List Nat := [43, 1, 22, 1, 1, 1, 1, 1]
private def b46 : List Nat := [4, 43, 1, 1, 1, 1, 1, 1]
private def b47 : List Nat := [8, 1, 1, 1, 1, 1, 1, 1]
private def b48 : List Nat := [1, 3, 1, 1, 1, 1, 1, 1]

def row17 : PriceRow :=
  ⟨17, [1303, 3361, 26407, 524221, 671743, 4194271, 10747903, 16777183],
    [222945802, 7131329924, 14882681344, 726984632, 673702783, 90870116, 6918772, 363488046],
    ([b0, b1, b2, b3, b4, b5, b6, b6, b7, b8, b9, b6, b10, b6, b6, b6,
      b11, b12, b13, b6, b14, b6, b6, b6, b12, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 35791777005⟩

private theorem row17_ok : row17.valid = true :=
  valid_of_check (by decide +kernel : checkRow row17 = true)

def row18 : PriceRow :=
  ⟨18, [1303, 3361, 524221, 671743, 4194271, 13520383, 16777183],
    [222945802, 7131329924, 726984632, 673702783, 90870116, 9245520610, 363488046],
    ([b15, b16, b17, b6, b18, b19, b20, b6, b21, b13, b14, b6, b22, b6, b6, b6] : List (List Nat)).flatten.toArray, 30147697499⟩

private theorem row18_ok : row18.valid = true :=
  valid_of_check (by decide +kernel : checkRow row18 = true)

def row19 : PriceRow :=
  ⟨19, [1303, 3361, 524221, 671743, 4194271, 10747903, 13520383, 16777183],
    [222945802, 7131329924, 726984632, 673702783, 90870116, 6918772, 9245520610, 363488046],
    ([b15, b16, b17, b6, b23, b9, b10, b6, b18, b19, b20, b6, b6, b6, b6, b6,
      b21, b13, b14, b6, b12, b6, b6, b6, b22, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 30154616271⟩

private theorem row19_ok : row19.valid = true :=
  valid_of_check (by decide +kernel : checkRow row19 = true)

def row20 : PriceRow :=
  ⟨20, [3361, 26407, 524221, 671743, 4194271, 13676287, 16777183],
    [7131329924, 14882681344, 726984632, 673702783, 90870112, 445981774, 363488046],
    ([b24, b25, b26, b6, b27, b28, b29, b6, b30, b13, b31, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 36007892990⟩

private theorem row20_ok : row20.valid = true :=
  valid_of_check (by decide +kernel : checkRow row20 = true)

def row21 : PriceRow :=
  ⟨21, [3361, 26407, 524221, 671743, 4194271, 10747903, 13676287, 16777183],
    [7131329924, 14882681344, 726984632, 673702783, 90870112, 6918772, 445981774, 363488046],
    ([b24, b25, b26, b6, b32, b9, b33, b6, b27, b28, b29, b6, b34, b6, b6, b6,
      b30, b13, b31, b6, b12, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 36014811762⟩

private theorem row21_ok : row21.valid = true :=
  valid_of_check (by decide +kernel : checkRow row21 = true)

def row22 : PriceRow :=
  ⟨22, [3361, 524221, 671743, 4194271, 13520383, 13676287, 16777183],
    [7131329924, 726984632, 673702783, 90870112, 9245520610, 445981774, 363488046],
    ([b35, b36, b37, b20, b38, b29, b39, b6, b40, b31, b22, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 30370732256⟩

private theorem row22_ok : row22.valid = true :=
  valid_of_check (by decide +kernel : checkRow row22 = true)

def row23 : PriceRow :=
  ⟨23, [3361, 524221, 671743, 4194271, 10747903, 13520383, 13676287, 16777183],
    [2554279844, 726984632, 673702783, 90870112, 6918772, 5550187, 445981774, 363488046],
    ([b41, b36, b42, b33, b43, b20, b6, b6, b38, b29, b34, b6, b39, b6, b6, b6,
      b40, b31, b12, b6, b22, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 5469263040⟩

private theorem row23_ok : row23.valid = true :=
  valid_of_check (by decide +kernel : checkRow row23 = true)

def row24 : PriceRow :=
  ⟨24, [1303, 3361, 26407, 524221, 671743, 4194271, 13770751, 16777183],
    [222945802, 7131329924, 14882681344, 726984632, 673702783, 90870116, 446843291, 363488046],
    ([b0, b1, b2, b3, b4, b5, b6, b6, b44, b45, b46, b6, b47, b6, b6, b6,
      b11, b12, b13, b6, b14, b6, b6, b6, b48, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 36231701524⟩

private theorem row24_ok : row24.valid = true :=
  valid_of_check (by decide +kernel : checkRow row24 = true)

def data : List PriceRow := [row17, row18, row19, row20, row21, row22, row23, row24]

theorem valid : ∀ r ∈ data, r.valid = true := by
  intro r hr
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row17_ok
  · exact row18_ok
  · exact row19_ok
  · exact row20_ok
  · exact row21_ok
  · exact row22_ok
  · exact row23_ok
  · exact row24_ok

#print axioms valid
end Support26407PackingPriceY2
