prelude
import Support26407PackingStream

namespace Support26407PackingPriceY1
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
private def b11 : List Nat := [446843291, 27214, 8236, 10, 1374982, 1, 1, 1]
private def b12 : List Nat := [43, 1, 22, 1, 1, 1, 1, 1]
private def b13 : List Nat := [1, 55, 22, 1, 1, 1, 1, 1]
private def b14 : List Nat := [4, 43, 1, 1, 1, 1, 1, 1]
private def b15 : List Nat := [8, 1, 1, 1, 1, 1, 1, 1]
private def b16 : List Nat := [6918772, 557929, 1, 1, 1, 3, 10, 1]
private def b17 : List Nat := [1084, 20, 1, 1, 1, 1, 1, 1]
private def b18 : List Nat := [12, 1, 1, 1, 1, 1, 1, 1]
private def b19 : List Nat := [3, 10, 1, 1, 1, 1, 1, 1]
private def b20 : List Nat := [54, 4, 1, 1, 1, 1, 1, 1]
private def b21 : List Nat := [11692855586, 222945802, 7131329924, 1403211041, 726984632, 3347605, 70972904, 1]
private def b22 : List Nat := [11631339732, 46023183, 213, 3404, 7111, 354, 548, 1]
private def b23 : List Nat := [673702783, 856878245, 168811, 686, 1085, 1, 8, 1]
private def b24 : List Nat := [1084, 19, 438, 1, 1, 1, 1, 1]
private def b25 : List Nat := [90870116, 105, 1903, 1, 15, 4, 1, 1]
private def b26 : List Nat := [9245520610, 42573430, 8393, 1, 14, 1, 1, 1]
private def b27 : List Nat := [64, 1, 1, 1, 1, 1, 1, 1]
private def b28 : List Nat := [15497, 4, 1, 1, 1, 1, 1, 1]
private def b29 : List Nat := [139, 1, 1, 1, 1, 1, 1, 1]
private def b30 : List Nat := [446843291, 27214, 8236, 10, 43, 1, 22, 1]
private def b31 : List Nat := [6918772, 557929, 1, 1, 1084, 20, 1, 1]
private def b32 : List Nat := [11692854375, 7131329924, 14882681344, 5633598677, 726984632, 70972904, 21521, 4]
private def b33 : List Nat := [11631339732, 213, 2206, 1, 7111, 548, 70, 1]
private def b34 : List Nat := [673702783, 168811, 28187604, 2164, 1085, 8, 2, 1]
private def b35 : List Nat := [1084, 438, 5, 1, 1, 1, 1, 1]
private def b36 : List Nat := [90870112, 1903, 282150, 1, 15, 1, 1, 1]
private def b37 : List Nat := [2779, 1, 1, 1, 1, 1, 1, 1]
private def b38 : List Nat := [445981774, 2074, 346250, 27, 1, 1, 6, 1]
private def b39 : List Nat := [43, 1, 1, 1, 1, 1, 1, 1]
private def b40 : List Nat := [1, 6, 1, 1, 1, 1, 1, 1]
private def b41 : List Nat := [1, 4, 1, 1, 1, 1, 1, 1]
private def b42 : List Nat := [446843291, 8235, 1374982, 1, 43, 22, 1, 1]
private def b43 : List Nat := [1, 22, 1, 1, 1, 1, 1, 1]
private def b44 : List Nat := [4, 1, 1, 1, 1, 1, 1, 1]
private def b45 : List Nat := [6918772, 1, 1, 10, 1084, 1, 1, 1]
private def b46 : List Nat := [3, 1, 1, 1, 1, 1, 1, 1]
private def b47 : List Nat := [55, 3, 1, 1, 1, 1, 1, 1]
private def b48 : List Nat := [54, 1, 1, 1, 1, 1, 1, 1]
private def b49 : List Nat := [11692854375, 7131329924, 726984632, 70972904, 11631339732, 213, 7111, 548]
private def b50 : List Nat := [673702783, 168811, 1085, 8, 1084, 438, 1, 1]
private def b51 : List Nat := [90870112, 1903, 15, 1, 2779, 1, 1, 1]
private def b52 : List Nat := [9245520610, 8393, 14, 1, 64, 1, 1, 1]
private def b53 : List Nat := [15497, 1, 1, 1, 1, 1, 1, 1]
private def b54 : List Nat := [445981774, 2074, 1, 1, 43, 1, 1, 1]
private def b55 : List Nat := [34, 1, 1, 1, 1, 1, 1, 1]
private def b56 : List Nat := [446843291, 8235, 43, 22, 1, 22, 1, 1]
private def b57 : List Nat := [363488046, 15, 2493890, 1, 12, 1, 337, 1]
private def b58 : List Nat := [2, 1, 1, 1, 1, 1, 1, 1]
private def b59 : List Nat := [175, 1, 1, 1, 1, 1, 1, 1]
private def b60 : List Nat := [113, 1, 2, 1, 1, 1, 1, 1]

def row8 : PriceRow :=
  ⟨8, [1303, 3361, 26407, 524221, 524287, 671743, 4194271, 13770751],
    [222945802, 7131329924, 14882681344, 726984632, 11631339732, 673702783, 90870116, 446843291],
    ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b7, b7, b7, b7, b7,
      b11, b12, b13, b7, b14, b7, b7, b7, b15, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 47499553210⟩

private theorem row8_ok : row8.valid = true :=
  valid_of_check (by decide +kernel : checkRow row8 = true)

def row9 : PriceRow :=
  ⟨9, [1303, 3361, 26407, 524221, 524287, 671743, 4194271, 10747903, 13770751],
    [222945802, 7131329924, 14882681344, 726984632, 11631339732, 673702783, 90870116, 6918772, 446843291],
    ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b7, b7, b7, b7, b7,
      b16, b17, b7, b7, b18, b7, b7, b7, b19, b7, b7, b7, b7, b7, b7, b7,
      b11, b12, b13, b7, b14, b7, b7, b7, b15, b7, b7, b7, b7, b7, b7, b7,
      b20, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 47506471982⟩

private theorem row9_ok : row9.valid = true :=
  valid_of_check (by decide +kernel : checkRow row9 = true)

def row10 : PriceRow :=
  ⟨10, [1303, 3361, 524221, 524287, 671743, 4194271, 13520383, 13770751],
    [222945802, 7131329924, 726984632, 11631339732, 673702783, 90870116, 9245520610, 446843291],
    ([b21, b22, b23, b24, b25, b10, b7, b7, b26, b27, b28, b7, b29, b7, b7, b7,
      b30, b13, b14, b7, b15, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 41862392476⟩

private theorem row10_ok : row10.valid = true :=
  valid_of_check (by decide +kernel : checkRow row10 = true)

def row11 : PriceRow :=
  ⟨11, [1303, 3361, 524221, 524287, 671743, 4194271, 10747903, 13520383, 13770751],
    [222945802, 7131329924, 726984632, 11631339732, 673702783, 90870116, 6918772, 9245520610, 446843291],
    ([b21, b22, b23, b24, b25, b10, b7, b7, b31, b7, b18, b7, b19, b7, b7, b7,
      b26, b27, b28, b7, b29, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7,
      b30, b13, b14, b7, b15, b7, b7, b7, b20, b7, b7, b7, b7, b7, b7, b7,
      b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 41869311248⟩

private theorem row11_ok : row11.valid = true :=
  valid_of_check (by decide +kernel : checkRow row11 = true)

def row12 : PriceRow :=
  ⟨12, [3361, 26407, 524221, 524287, 671743, 4194271, 13676287, 13770751],
    [7131329924, 14882681344, 726984632, 11631339732, 673702783, 90870112, 445981774, 446843291],
    ([b32, b33, b34, b35, b36, b37, b7, b7, b38, b39, b40, b7, b41, b7, b7, b7,
      b42, b43, b44, b7, b15, b7, b7, b7, b18, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 47722587967⟩

private theorem row12_ok : row12.valid = true :=
  valid_of_check (by decide +kernel : checkRow row12 = true)

def row13 : PriceRow :=
  ⟨13, [3361, 26407, 524221, 524287, 671743, 4194271, 10747903, 13676287, 13770751],
    [7131329924, 14882681344, 726984632, 11631339732, 673702783, 90870112, 6918772, 445981774, 446843291],
    ([b32, b33, b34, b35, b36, b37, b7, b7, b45, b7, b18, b7, b46, b7, b7, b7,
      b38, b39, b40, b7, b41, b7, b7, b7, b47, b7, b7, b7, b7, b7, b7, b7,
      b42, b43, b44, b7, b15, b7, b7, b7, b48, b7, b7, b7, b7, b7, b7, b7,
      b18, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 47729506739⟩

private theorem row13_ok : row13.valid = true :=
  valid_of_check (by decide +kernel : checkRow row13 = true)

def row14 : PriceRow :=
  ⟨14, [3361, 524221, 524287, 671743, 4194271, 13520383, 13676287, 13770751],
    [7131329924, 726984632, 11631339732, 673702783, 90870112, 9245520610, 445981774, 446843291],
    ([b49, b50, b51, b7, b52, b53, b29, b7, b54, b40, b41, b7, b55, b7, b7, b7,
      b56, b44, b15, b7, b7, b7, b7, b7, b18, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 42085427233⟩

private theorem row14_ok : row14.valid = true :=
  valid_of_check (by decide +kernel : checkRow row14 = true)

def row16 : PriceRow :=
  ⟨16, [1303, 3361, 26407, 524221, 671743, 4194271, 16777183],
    [222945802, 7131329924, 14882681344, 726984632, 673702783, 90870116, 363488046],
    ([b0, b1, b4, b5, b8, b9, b7, b7, b57, b58, b59, b7, b60, b7, b7, b7] : List (List Nat)).flatten.toArray, 35784858233⟩

private theorem row16_ok : row16.valid = true :=
  valid_of_check (by decide +kernel : checkRow row16 = true)

def data : List PriceRow := [row8, row9, row10, row11, row12, row13, row14, row16]

theorem valid : ∀ r ∈ data, r.valid = true := by
  intro r hr
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row8_ok
  · exact row9_ok
  · exact row10_ok
  · exact row11_ok
  · exact row12_ok
  · exact row13_ok
  · exact row14_ok
  · exact row16_ok

#print axioms valid
end Support26407PackingPriceY1
