prelude
import Support26407PackingStream

namespace Support26407PackingPriceY0
open Support26407PackingPrices Support26407PackingStream
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def b0 : List Nat := [11692855586, 222945802, 7131329924, 1403211041, 14882681344, 8648710, 5633598677, 1087474]
private def b1 : List Nat := [726984632, 3347605, 70972904, 1, 21521, 23, 4, 1]
private def b2 : List Nat := [11631339732, 46023183, 213, 3404, 2206, 7, 1, 2]
private def b3 : List Nat := [7111, 354, 548, 1, 70, 1, 1, 1]
private def b4 : List Nat := [673702783, 856878245, 168811, 686, 28187604, 5410, 2164, 1]
private def b5 : List Nat := [1085, 1, 8, 1, 2, 1, 1, 1]
private def b6 : List Nat := [1084, 19, 438, 1, 5, 1, 1, 1]
private def b7 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1]
private def b8 : List Nat := [90870116, 105, 1903, 1, 282257, 218, 1, 1]
private def b9 : List Nat := [15, 4, 1, 1, 1, 1, 1, 1]
private def b10 : List Nat := [2779, 2, 1, 1, 1, 1, 1, 1]
private def b11 : List Nat := [6918772, 557929, 1, 1, 1, 3, 10, 1]
private def b12 : List Nat := [1084, 20, 1, 1, 1, 1, 1, 1]
private def b13 : List Nat := [12, 1, 1, 1, 1, 1, 1, 1]
private def b14 : List Nat := [3, 10, 1, 1, 1, 1, 1, 1]
private def b15 : List Nat := [11692855586, 222945802, 7131329924, 1403211041, 726984632, 3347605, 70972904, 1]
private def b16 : List Nat := [11631339732, 46023183, 213, 3404, 7111, 354, 548, 1]
private def b17 : List Nat := [673702783, 856878245, 168811, 686, 1085, 1, 8, 1]
private def b18 : List Nat := [1084, 19, 438, 1, 1, 1, 1, 1]
private def b19 : List Nat := [90870116, 105, 1903, 1, 15, 4, 1, 1]
private def b20 : List Nat := [9245520610, 42573430, 8393, 1, 14, 1, 1, 1]
private def b21 : List Nat := [64, 1, 1, 1, 1, 1, 1, 1]
private def b22 : List Nat := [15497, 4, 1, 1, 1, 1, 1, 1]
private def b23 : List Nat := [139, 1, 1, 1, 1, 1, 1, 1]
private def b24 : List Nat := [6918772, 557929, 1, 1, 1084, 20, 1, 1]
private def b25 : List Nat := [11692854375, 7131329924, 14882681344, 5633598677, 726984632, 70972904, 21521, 4]
private def b26 : List Nat := [11631339732, 213, 2206, 1, 7111, 548, 70, 1]
private def b27 : List Nat := [673702783, 168811, 28187604, 2164, 1085, 8, 2, 1]
private def b28 : List Nat := [1084, 438, 5, 1, 1, 1, 1, 1]
private def b29 : List Nat := [90870112, 1903, 282150, 1, 15, 1, 1, 1]
private def b30 : List Nat := [2779, 1, 1, 1, 1, 1, 1, 1]
private def b31 : List Nat := [445981774, 2074, 346250, 27, 1, 1, 6, 1]
private def b32 : List Nat := [43, 1, 1, 1, 1, 1, 1, 1]
private def b33 : List Nat := [1, 6, 1, 1, 1, 1, 1, 1]
private def b34 : List Nat := [1, 4, 1, 1, 1, 1, 1, 1]
private def b35 : List Nat := [6918772, 1, 1, 10, 1084, 1, 1, 1]
private def b36 : List Nat := [3, 1, 1, 1, 1, 1, 1, 1]
private def b37 : List Nat := [55, 3, 1, 1, 1, 1, 1, 1]
private def b38 : List Nat := [11692854375, 7131329924, 726984632, 70972904, 11631339732, 213, 7111, 548]
private def b39 : List Nat := [673702783, 168811, 1085, 8, 1084, 438, 1, 1]
private def b40 : List Nat := [90870112, 1903, 15, 1, 2779, 1, 1, 1]
private def b41 : List Nat := [9245520610, 8393, 14, 1, 64, 1, 1, 1]
private def b42 : List Nat := [15497, 1, 1, 1, 1, 1, 1, 1]
private def b43 : List Nat := [445981774, 2074, 1, 1, 43, 1, 1, 1]
private def b44 : List Nat := [34, 1, 1, 1, 1, 1, 1, 1]
private def b45 : List Nat := [6918772, 1, 1084, 1, 1, 1, 1, 1]

def row0 : PriceRow :=
  ⟨0, [1303, 3361, 26407, 524221, 524287, 671743, 4194271],
    [222945802, 7131329924, 14882681344, 726984632, 11631339732, 673702783, 90870116],
    ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 47052709919⟩

private theorem row0_ok : row0.valid = true :=
  valid_of_check (by decide +kernel : checkRow row0 = true)

def row1 : PriceRow :=
  ⟨1, [1303, 3361, 26407, 524221, 524287, 671743, 4194271, 10747903],
    [222945802, 7131329924, 14882681344, 726984632, 11631339732, 673702783, 90870116, 6918772],
    ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b7, b7, b7, b7, b7,
      b11, b12, b7, b7, b13, b7, b7, b7, b14, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 47059628691⟩

private theorem row1_ok : row1.valid = true :=
  valid_of_check (by decide +kernel : checkRow row1 = true)

def row2 : PriceRow :=
  ⟨2, [1303, 3361, 524221, 524287, 671743, 4194271, 13520383],
    [222945802, 7131329924, 726984632, 11631339732, 673702783, 90870116, 9245520610],
    ([b15, b16, b17, b18, b19, b10, b7, b7, b20, b21, b22, b7, b23, b7, b7, b7] : List (List Nat)).flatten.toArray, 41415549185⟩

private theorem row2_ok : row2.valid = true :=
  valid_of_check (by decide +kernel : checkRow row2 = true)

def row3 : PriceRow :=
  ⟨3, [1303, 3361, 524221, 524287, 671743, 4194271, 10747903, 13520383],
    [222945802, 7131329924, 726984632, 11631339732, 673702783, 90870116, 6918772, 9245520610],
    ([b15, b16, b17, b18, b19, b10, b7, b7, b24, b7, b13, b7, b14, b7, b7, b7,
      b20, b21, b22, b7, b23, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 41422467957⟩

private theorem row3_ok : row3.valid = true :=
  valid_of_check (by decide +kernel : checkRow row3 = true)

def row4 : PriceRow :=
  ⟨4, [3361, 26407, 524221, 524287, 671743, 4194271, 13676287],
    [7131329924, 14882681344, 726984632, 11631339732, 673702783, 90870112, 445981774],
    ([b25, b26, b27, b28, b29, b30, b7, b7, b31, b32, b33, b7, b34, b7, b7, b7] : List (List Nat)).flatten.toArray, 47275744676⟩

private theorem row4_ok : row4.valid = true :=
  valid_of_check (by decide +kernel : checkRow row4 = true)

def row5 : PriceRow :=
  ⟨5, [3361, 26407, 524221, 524287, 671743, 4194271, 10747903, 13676287],
    [7131329924, 14882681344, 726984632, 11631339732, 673702783, 90870112, 6918772, 445981774],
    ([b25, b26, b27, b28, b29, b30, b7, b7, b35, b7, b13, b7, b36, b7, b7, b7,
      b31, b32, b33, b7, b34, b7, b7, b7, b37, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 47282663448⟩

private theorem row5_ok : row5.valid = true :=
  valid_of_check (by decide +kernel : checkRow row5 = true)

def row6 : PriceRow :=
  ⟨6, [3361, 524221, 524287, 671743, 4194271, 13520383, 13676287],
    [7131329924, 726984632, 11631339732, 673702783, 90870112, 9245520610, 445981774],
    ([b38, b39, b40, b7, b41, b42, b23, b7, b43, b33, b34, b7, b44, b7, b7, b7] : List (List Nat)).flatten.toArray, 41638583942⟩

private theorem row6_ok : row6.valid = true :=
  valid_of_check (by decide +kernel : checkRow row6 = true)

def row7 : PriceRow :=
  ⟨7, [3361, 524221, 524287, 671743, 4194271, 10747903, 13520383, 13676287],
    [7131329924, 726984632, 11631339732, 673702783, 90870112, 6918772, 9245520610, 445981774],
    ([b38, b39, b40, b7, b45, b13, b36, b7, b41, b42, b23, b7, b7, b7, b7, b7,
      b43, b33, b34, b7, b37, b7, b7, b7, b44, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 41645502714⟩

private theorem row7_ok : row7.valid = true :=
  valid_of_check (by decide +kernel : checkRow row7 = true)

def data : List PriceRow := [row0, row1, row2, row3, row4, row5, row6, row7]

theorem valid : ∀ r ∈ data, r.valid = true := by
  intro r hr
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0_ok
  · exact row1_ok
  · exact row2_ok
  · exact row3_ok
  · exact row4_ok
  · exact row5_ok
  · exact row6_ok
  · exact row7_ok

#print axioms valid
end Support26407PackingPriceY0
