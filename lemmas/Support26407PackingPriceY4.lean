prelude
import Support26407PackingStream

namespace Support26407PackingPriceY4
open Support26407PackingPrices Support26407PackingStream
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def b0 : List Nat := [11692855586, 222945802, 7131329924, 1403211041, 726984632, 3347605, 70972904, 1]
private def b1 : List Nat := [11631339732, 46023183, 213, 3404, 7111, 354, 548, 1]
private def b2 : List Nat := [673702783, 856878245, 168811, 686, 1085, 1, 8, 1]
private def b3 : List Nat := [1084, 19, 438, 1, 1, 1, 1, 1]
private def b4 : List Nat := [9245520610, 42573430, 8393, 1, 14, 1, 1, 1]
private def b5 : List Nat := [64, 1, 1, 1, 1, 1, 1, 1]
private def b6 : List Nat := [15497, 4, 1, 1, 1, 1, 1, 1]
private def b7 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1]
private def b8 : List Nat := [931358701, 2860124, 1, 1, 23, 1, 2, 1]
private def b9 : List Nat := [113, 1, 1, 1, 1, 1, 1, 1]
private def b10 : List Nat := [26345, 1, 1, 1, 1, 1, 1, 1]
private def b11 : List Nat := [6918772, 557929, 1, 1, 1084, 20, 1, 1]
private def b12 : List Nat := [12, 1, 1, 1, 1, 1, 1, 1]
private def b13 : List Nat := [23, 1, 1, 1, 1, 1, 1, 1]
private def b14 : List Nat := [11692854375, 7131329924, 14882681344, 5633598677, 726984632, 70972904, 21521, 4]
private def b15 : List Nat := [11631339732, 213, 2206, 1, 7111, 548, 70, 1]
private def b16 : List Nat := [673702783, 168811, 28187604, 2164, 1085, 8, 2, 1]
private def b17 : List Nat := [1084, 438, 5, 1, 1, 1, 1, 1]
private def b18 : List Nat := [445981774, 2074, 346250, 27, 1, 1, 6, 1]
private def b19 : List Nat := [43, 1, 1, 1, 1, 1, 1, 1]
private def b20 : List Nat := [1, 6, 1, 1, 1, 1, 1, 1]
private def b21 : List Nat := [931358701, 1, 846873, 1, 23, 2, 1, 1]
private def b22 : List Nat := [1091, 1, 1, 1, 1, 1, 1, 1]
private def b23 : List Nat := [6918772, 1, 1, 10, 1084, 1, 1, 1]
private def b24 : List Nat := [55, 3, 1, 1, 1, 1, 1, 1]
private def b25 : List Nat := [11692854375, 7131329924, 726984632, 70972904, 11631339732, 213, 7111, 548]
private def b26 : List Nat := [673702783, 168811, 1085, 8, 1084, 438, 1, 1]
private def b27 : List Nat := [9245520610, 8393, 14, 1, 64, 1, 1, 1]
private def b28 : List Nat := [15497, 1, 1, 1, 1, 1, 1, 1]
private def b29 : List Nat := [445981774, 2074, 1, 1, 43, 1, 1, 1]
private def b30 : List Nat := [34, 1, 1, 1, 1, 1, 1, 1]
private def b31 : List Nat := [931358701, 1, 23, 2, 113, 1, 1, 1]
private def b32 : List Nat := [6918772, 1, 1084, 1, 1, 1, 1, 1]
private def b33 : List Nat := [11692855586, 222945802, 7131329924, 1403211041, 14882681344, 8648710, 5633598677, 1087474]
private def b34 : List Nat := [726984632, 3347605, 70972904, 1, 21521, 23, 4, 1]
private def b35 : List Nat := [11631339732, 46023183, 213, 3404, 2206, 7, 1, 2]
private def b36 : List Nat := [7111, 354, 548, 1, 70, 1, 1, 1]
private def b37 : List Nat := [673702783, 856878245, 168811, 686, 28187604, 5410, 2164, 1]
private def b38 : List Nat := [1085, 1, 8, 1, 2, 1, 1, 1]
private def b39 : List Nat := [1084, 19, 438, 1, 5, 1, 1, 1]
private def b40 : List Nat := [446843291, 27214, 8236, 10, 1374982, 1, 1, 1]
private def b41 : List Nat := [43, 1, 22, 1, 1, 1, 1, 1]
private def b42 : List Nat := [1, 55, 22, 1, 1, 1, 1, 1]
private def b43 : List Nat := [4, 43, 1, 1, 1, 1, 1, 1]
private def b44 : List Nat := [931358701, 2860124, 1, 1, 846873, 1, 1, 1]
private def b45 : List Nat := [23, 1, 2, 1, 1, 1, 1, 1]
private def b46 : List Nat := [6918772, 557929, 1, 1, 1, 3, 10, 1]
private def b47 : List Nat := [1084, 20, 1, 1, 1, 1, 1, 1]
private def b48 : List Nat := [54, 4, 1, 1, 1, 1, 1, 1]

def row34 : PriceRow :=
  ⟨34, [1303, 3361, 524221, 524287, 671743, 13520383, 33554167],
    [222945802, 7131329924, 726984632, 11631339732, 673702783, 9245520610, 931358701],
    ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 42256037770⟩

private theorem row34_ok : row34.valid = true :=
  valid_of_check (by decide +kernel : checkRow row34 = true)

def row35 : PriceRow :=
  ⟨35, [1303, 3361, 524221, 524287, 671743, 10747903, 13520383, 33554167],
    [222945802, 7131329924, 726984632, 11631339732, 673702783, 6918772, 9245520610, 931358701],
    ([b0, b1, b2, b3, b11, b7, b12, b7, b4, b5, b6, b7, b7, b7, b7, b7,
      b8, b9, b10, b7, b13, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 42262956542⟩

private theorem row35_ok : row35.valid = true :=
  valid_of_check (by decide +kernel : checkRow row35 = true)

def row36 : PriceRow :=
  ⟨36, [3361, 26407, 524221, 524287, 671743, 13676287, 33554167],
    [7131329924, 14882681344, 726984632, 11631339732, 673702783, 445981774, 931358701],
    ([b14, b15, b16, b17, b18, b19, b20, b7, b21, b9, b10, b7, b22, b7, b7, b7] : List (List Nat)).flatten.toArray, 48116233265⟩

private theorem row36_ok : row36.valid = true :=
  valid_of_check (by decide +kernel : checkRow row36 = true)

def row37 : PriceRow :=
  ⟨37, [3361, 26407, 524221, 524287, 671743, 10747903, 13676287, 33554167],
    [7131329924, 14882681344, 726984632, 11631339732, 673702783, 6918772, 445981774, 931358701],
    ([b14, b15, b16, b17, b23, b7, b12, b7, b18, b19, b20, b7, b24, b7, b7, b7,
      b21, b9, b10, b7, b13, b7, b7, b7, b22, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 48123152037⟩

private theorem row37_ok : row37.valid = true :=
  valid_of_check (by decide +kernel : checkRow row37 = true)

def row38 : PriceRow :=
  ⟨38, [3361, 524221, 524287, 671743, 13520383, 13676287, 33554167],
    [7131329924, 726984632, 11631339732, 673702783, 9245520610, 445981774, 931358701],
    ([b25, b26, b27, b28, b29, b20, b30, b7, b31, b10, b7, b7, b22, b7, b7, b7] : List (List Nat)).flatten.toArray, 42479072531⟩

private theorem row38_ok : row38.valid = true :=
  valid_of_check (by decide +kernel : checkRow row38 = true)

def row39 : PriceRow :=
  ⟨39, [3361, 524221, 524287, 671743, 10747903, 13520383, 13676287, 33554167],
    [7131329924, 726984632, 11631339732, 673702783, 6918772, 9245520610, 445981774, 931358701],
    ([b25, b26, b32, b12, b27, b28, b7, b7, b29, b20, b24, b7, b30, b7, b7, b7,
      b31, b10, b13, b7, b7, b7, b7, b7, b22, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 42485991303⟩

private theorem row39_ok : row39.valid = true :=
  valid_of_check (by decide +kernel : checkRow row39 = true)

def row40 : PriceRow :=
  ⟨40, [1303, 3361, 26407, 524221, 524287, 671743, 13770751, 33554167],
    [222945802, 7131329924, 14882681344, 726984632, 11631339732, 673702783, 446843291, 931358701],
    ([b33, b34, b35, b36, b37, b38, b39, b7, b40, b41, b42, b7, b43, b7, b7, b7,
      b44, b45, b9, b7, b10, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 48340041795⟩

private theorem row40_ok : row40.valid = true :=
  valid_of_check (by decide +kernel : checkRow row40 = true)

def row41 : PriceRow :=
  ⟨41, [1303, 3361, 26407, 524221, 524287, 671743, 10747903, 13770751, 33554167],
    [222945802, 7131329924, 14882681344, 726984632, 11631339732, 673702783, 6918772, 446843291, 931358701],
    ([b33, b34, b35, b36, b37, b38, b39, b7, b46, b47, b7, b7, b12, b7, b7, b7,
      b40, b41, b42, b7, b43, b7, b7, b7, b48, b7, b7, b7, b7, b7, b7, b7,
      b44, b45, b9, b7, b10, b7, b7, b7, b13, b7, b7, b7, b7, b7, b7, b7,
      b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7, b7] : List (List Nat)).flatten.toArray, 48346960567⟩

private theorem row41_ok : row41.valid = true :=
  valid_of_check (by decide +kernel : checkRow row41 = true)

def data : List PriceRow := [row34, row35, row36, row37, row38, row39, row40, row41]

theorem valid : ∀ r ∈ data, r.valid = true := by
  intro r hr
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row34_ok
  · exact row35_ok
  · exact row36_ok
  · exact row37_ok
  · exact row38_ok
  · exact row39_ok
  · exact row40_ok
  · exact row41_ok

#print axioms valid
end Support26407PackingPriceY4
