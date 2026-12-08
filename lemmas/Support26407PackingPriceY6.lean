prelude
import Support26407PackingStream

namespace Support26407PackingPriceY6
open Support26407PackingPrices Support26407PackingStream
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def b0 : List Nat := [11692855586, 222945802, 7131329924, 1403211041, 726984632, 3347605, 70972904, 1]
private def b1 : List Nat := [673702783, 856878245, 168811, 686, 1085, 1, 8, 1]
private def b2 : List Nat := [6918772, 557929, 1, 1, 1084, 20, 1, 1]
private def b3 : List Nat := [12, 1, 1, 1, 1, 1, 1, 1]
private def b4 : List Nat := [9245520610, 42573430, 8393, 1, 14, 1, 1, 1]
private def b5 : List Nat := [15497, 4, 1, 1, 1, 1, 1, 1]
private def b6 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1]
private def b7 : List Nat := [363488046, 15, 2493890, 1, 2, 1, 1, 1]
private def b8 : List Nat := [175, 1, 1, 1, 1, 1, 1, 1]
private def b9 : List Nat := [2, 1, 1, 1, 1, 1, 1, 1]
private def b10 : List Nat := [4, 1, 1, 1, 1, 1, 1, 1]
private def b11 : List Nat := [931358701, 2860124, 1, 1, 23, 1, 2, 1]
private def b12 : List Nat := [26345, 1, 1, 1, 1, 1, 1, 1]
private def b13 : List Nat := [23, 1, 1, 1, 1, 1, 1, 1]
private def b14 : List Nat := [11692854375, 7131329924, 14882681344, 5633598677, 726984632, 70972904, 21521, 4]
private def b15 : List Nat := [673702783, 168811, 28187604, 2164, 1085, 8, 2, 1]
private def b16 : List Nat := [445981774, 2074, 346250, 27, 1, 1, 6, 1]
private def b17 : List Nat := [1, 6, 1, 1, 1, 1, 1, 1]
private def b18 : List Nat := [363488046, 2493881, 12, 337, 2, 1, 1, 1]
private def b19 : List Nat := [931358701, 1, 846873, 1, 23, 2, 1, 1]
private def b20 : List Nat := [1091, 1, 1, 1, 1, 1, 1, 1]
private def b21 : List Nat := [6918772, 1, 1, 10, 1084, 1, 1, 1]
private def b22 : List Nat := [55, 3, 1, 1, 1, 1, 1, 1]
private def b23 : List Nat := [11692854375, 7131329924, 726984632, 70972904, 673702783, 168811, 1085, 8]
private def b24 : List Nat := [9245520610, 8393, 14, 1, 15497, 1, 1, 1]
private def b25 : List Nat := [445981774, 2074, 1, 1, 1, 6, 1, 1]
private def b26 : List Nat := [34, 1, 1, 1, 1, 1, 1, 1]
private def b27 : List Nat := [363488046, 2493881, 2, 1, 175, 1, 1, 1]
private def b28 : List Nat := [931358701, 1, 23, 2, 26345, 1, 1, 1]
private def b29 : List Nat := [11692855586, 222945802, 7131329924, 1403211041, 14882681344, 8648710, 5633598677, 1087474]
private def b30 : List Nat := [726984632, 3347605, 70972904, 1, 21521, 23, 4, 1]
private def b31 : List Nat := [673702783, 856878245, 168811, 686, 28187604, 5410, 2164, 1]
private def b32 : List Nat := [1085, 1, 8, 1, 2, 1, 1, 1]
private def b33 : List Nat := [446843291, 27214, 8236, 10, 1374982, 1, 1, 1]
private def b34 : List Nat := [43, 1, 22, 1, 1, 1, 1, 1]
private def b35 : List Nat := [4, 43, 1, 1, 1, 1, 1, 1]
private def b36 : List Nat := [363488046, 15, 2493890, 1, 12, 1, 337, 1]
private def b37 : List Nat := [1, 3, 1, 1, 1, 1, 1, 1]
private def b38 : List Nat := [931358701, 2860124, 1, 1, 846873, 1, 1, 1]
private def b39 : List Nat := [23, 1, 2, 1, 1, 1, 1, 1]
private def b40 : List Nat := [6918772, 557929, 1, 1, 1, 3, 10, 1]
private def b41 : List Nat := [1084, 20, 1, 1, 1, 1, 1, 1]
private def b42 : List Nat := [54, 4, 1, 1, 1, 1, 1, 1]
private def b43 : List Nat := [446843291, 27214, 8236, 10, 43, 1, 22, 1]
private def b44 : List Nat := [446843291, 8235, 1374982, 1, 43, 22, 1, 1]

def row51 : PriceRow :=
  ⟨51, [1303, 3361, 524221, 671743, 10747903, 13520383, 16777183, 33554167],
    [222945802, 7131329924, 726984632, 673702783, 6918772, 9245520610, 363488046, 931358701],
    ([b0, b1, b2, b3, b4, b5, b6, b6, b7, b8, b9, b6, b10, b6, b6, b6,
      b11, b12, b13, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 30995104856⟩

private theorem row51_ok : row51.valid = true :=
  valid_of_check (by decide +kernel : checkRow row51 = true)

def row52 : PriceRow :=
  ⟨52, [3361, 26407, 524221, 671743, 13676287, 16777183, 33554167],
    [7131329924, 14882681344, 726984632, 673702783, 445981774, 363488046, 931358701],
    ([b14, b15, b16, b17, b18, b8, b6, b6, b19, b12, b20, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 36848381579⟩

private theorem row52_ok : row52.valid = true :=
  valid_of_check (by decide +kernel : checkRow row52 = true)

def row53 : PriceRow :=
  ⟨53, [3361, 26407, 524221, 671743, 10747903, 13676287, 16777183, 33554167],
    [7131329924, 14882681344, 726984632, 673702783, 6918772, 445981774, 363488046, 931358701],
    ([b14, b15, b21, b3, b16, b17, b22, b6, b18, b8, b9, b6, b6, b6, b6, b6,
      b19, b12, b13, b6, b20, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 36855300351⟩

private theorem row53_ok : row53.valid = true :=
  valid_of_check (by decide +kernel : checkRow row53 = true)

def row54 : PriceRow :=
  ⟨54, [3361, 524221, 671743, 13520383, 13676287, 16777183, 33554167],
    [7131329924, 726984632, 673702783, 9245520610, 445981774, 363488046, 931358701],
    ([b23, b24, b25, b26, b27, b10, b6, b6, b28, b6, b20, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 31211220845⟩

private theorem row54_ok : row54.valid = true :=
  valid_of_check (by decide +kernel : checkRow row54 = true)

def row56 : PriceRow :=
  ⟨56, [1303, 3361, 26407, 524221, 671743, 13770751, 16777183, 33554167],
    [222945802, 7131329924, 14882681344, 726984632, 673702783, 446843291, 363488046, 931358701],
    ([b29, b30, b31, b32, b33, b34, b35, b6, b36, b9, b8, b6, b37, b6, b6, b6,
      b38, b39, b12, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 37072190109⟩

private theorem row56_ok : row56.valid = true :=
  valid_of_check (by decide +kernel : checkRow row56 = true)

def row57 : PriceRow :=
  ⟨57, [1303, 3361, 26407, 524221, 671743, 10747903, 13770751, 16777183, 33554167],
    [222945802, 7131329924, 14882681344, 726984632, 673702783, 6918772, 446843291, 363488046, 931358701],
    ([b29, b30, b31, b32, b40, b41, b3, b6, b33, b34, b35, b6, b42, b6, b6, b6,
      b36, b9, b8, b6, b9, b6, b6, b6, b37, b6, b6, b6, b6, b6, b6, b6,
      b38, b39, b12, b6, b13, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6,
      b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 37079108881⟩

private theorem row57_ok : row57.valid = true :=
  valid_of_check (by decide +kernel : checkRow row57 = true)

def row58 : PriceRow :=
  ⟨58, [1303, 3361, 524221, 671743, 13520383, 13770751, 16777183, 33554167],
    [222945802, 7131329924, 726984632, 673702783, 9245520610, 446843291, 363488046, 931358701],
    ([b0, b1, b4, b5, b43, b35, b6, b6, b7, b8, b10, b6, b37, b6, b6, b6,
      b11, b12, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 31435029375⟩

private theorem row58_ok : row58.valid = true :=
  valid_of_check (by decide +kernel : checkRow row58 = true)

def row60 : PriceRow :=
  ⟨60, [3361, 26407, 524221, 671743, 13676287, 13770751, 16777183, 33554167],
    [7131329924, 14882681344, 726984632, 673702783, 445981774, 446843291, 363488046, 931358701],
    ([b14, b15, b16, b17, b44, b10, b3, b6, b18, b8, b6, b6, b6, b6, b6, b6,
      b19, b12, b20, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6, b6] : List (List Nat)).flatten.toArray, 37295224870⟩

private theorem row60_ok : row60.valid = true :=
  valid_of_check (by decide +kernel : checkRow row60 = true)

def data : List PriceRow := [row51, row52, row53, row54, row56, row57, row58, row60]

theorem valid : ∀ r ∈ data, r.valid = true := by
  intro r hr
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row51_ok
  · exact row52_ok
  · exact row53_ok
  · exact row54_ok
  · exact row56_ok
  · exact row57_ok
  · exact row58_ok
  · exact row60_ok

#print axioms valid
end Support26407PackingPriceY6
