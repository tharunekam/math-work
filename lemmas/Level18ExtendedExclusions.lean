import Unitary53OddPaths
import ExtendedSeed53

/-! Exclude the 263 recorded classes for the exponent of the repeated odd prime 53. -/
namespace Extended53

set_option maxRecDepth 20000

private theorem prime_1013 : Nat.Prime 1013 :=
  Repeated53Levels.prime_of_lucas 1013 3 3 [(2, 2), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1019 : Nat.Prime 1019 :=
  Repeated53Levels.prime_of_lucas 1019 2 3 [(2, 1), (509, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 509))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1021 : Nat.Prime 1021 :=
  Repeated53Levels.prime_of_lucas 1021 10 3 [(2, 2), (3, 1), (5, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1033 : Nat.Prime 1033 :=
  Repeated53Levels.prime_of_lucas 1033 5 3 [(2, 3), (3, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1039 : Nat.Prime 1039 :=
  Repeated53Levels.prime_of_lucas 1039 3 3 [(2, 1), (3, 1), (173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 173))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1051 : Nat.Prime 1051 :=
  Repeated53Levels.prime_of_lucas 1051 7 3 [(2, 1), (3, 1), (5, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1061 : Nat.Prime 1061 :=
  Repeated53Levels.prime_of_lucas 1061 2 3 [(2, 2), (5, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1091 : Nat.Prime 1091 :=
  Repeated53Levels.prime_of_lucas 1091 2 3 [(2, 1), (5, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1093 : Nat.Prime 1093 :=
  Repeated53Levels.prime_of_lucas 1093 5 3 [(2, 2), (3, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1097 : Nat.Prime 1097 :=
  Repeated53Levels.prime_of_lucas 1097 3 3 [(2, 3), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1103 : Nat.Prime 1103 :=
  Repeated53Levels.prime_of_lucas 1103 5 3 [(2, 1), (19, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1109 : Nat.Prime 1109 :=
  Repeated53Levels.prime_of_lucas 1109 2 3 [(2, 2), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1123 : Nat.Prime 1123 :=
  Repeated53Levels.prime_of_lucas 1123 2 3 [(2, 1), (3, 1), (11, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1129 : Nat.Prime 1129 :=
  Repeated53Levels.prime_of_lucas 1129 11 3 [(2, 3), (3, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1153 : Nat.Prime 1153 :=
  Repeated53Levels.prime_of_lucas 1153 5 3 [(2, 7), (3, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1181 : Nat.Prime 1181 :=
  Repeated53Levels.prime_of_lucas 1181 7 3 [(2, 2), (5, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1193 : Nat.Prime 1193 :=
  Repeated53Levels.prime_of_lucas 1193 3 3 [(2, 3), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1201 : Nat.Prime 1201 :=
  Repeated53Levels.prime_of_lucas 1201 11 3 [(2, 4), (3, 1), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1217 : Nat.Prime 1217 :=
  Repeated53Levels.prime_of_lucas 1217 3 3 [(2, 6), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1223 : Nat.Prime 1223 :=
  Repeated53Levels.prime_of_lucas 1223 5 3 [(2, 1), (13, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1229 : Nat.Prime 1229 :=
  Repeated53Levels.prime_of_lucas 1229 2 3 [(2, 2), (307, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 307))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1249 : Nat.Prime 1249 :=
  Repeated53Levels.prime_of_lucas 1249 7 3 [(2, 5), (3, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1259 : Nat.Prime 1259 :=
  Repeated53Levels.prime_of_lucas 1259 2 3 [(2, 1), (17, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1277 : Nat.Prime 1277 :=
  Repeated53Levels.prime_of_lucas 1277 2 3 [(2, 2), (11, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1283 : Nat.Prime 1283 :=
  Repeated53Levels.prime_of_lucas 1283 2 3 [(2, 1), (641, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 641))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1291 : Nat.Prime 1291 :=
  Repeated53Levels.prime_of_lucas 1291 2 3 [(2, 1), (3, 1), (5, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1297 : Nat.Prime 1297 :=
  Repeated53Levels.prime_of_lucas 1297 10 3 [(2, 4), (3, 4)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1303 : Nat.Prime 1303 :=
  Repeated53Levels.prime_of_lucas 1303 6 3 [(2, 1), (3, 1), (7, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1307 : Nat.Prime 1307 :=
  Repeated53Levels.prime_of_lucas 1307 2 3 [(2, 1), (653, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 653))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1321 : Nat.Prime 1321 :=
  Repeated53Levels.prime_of_lucas 1321 13 3 [(2, 3), (3, 1), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1361 : Nat.Prime 1361 :=
  Repeated53Levels.prime_of_lucas 1361 3 3 [(2, 4), (5, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1367 : Nat.Prime 1367 :=
  Repeated53Levels.prime_of_lucas 1367 5 3 [(2, 1), (683, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 683))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1381 : Nat.Prime 1381 :=
  Repeated53Levels.prime_of_lucas 1381 2 3 [(2, 2), (3, 1), (5, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1399 : Nat.Prime 1399 :=
  Repeated53Levels.prime_of_lucas 1399 13 3 [(2, 1), (3, 1), (233, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 233))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1409 : Nat.Prime 1409 :=
  Repeated53Levels.prime_of_lucas 1409 3 3 [(2, 7), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1423 : Nat.Prime 1423 :=
  Repeated53Levels.prime_of_lucas 1423 3 3 [(2, 1), (3, 2), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1427 : Nat.Prime 1427 :=
  Repeated53Levels.prime_of_lucas 1427 2 3 [(2, 1), (23, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1439 : Nat.Prime 1439 :=
  Repeated53Levels.prime_of_lucas 1439 7 3 [(2, 1), (719, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 719))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1447 : Nat.Prime 1447 :=
  Repeated53Levels.prime_of_lucas 1447 3 3 [(2, 1), (3, 1), (241, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 241))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1451 : Nat.Prime 1451 :=
  Repeated53Levels.prime_of_lucas 1451 2 3 [(2, 1), (5, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1487 : Nat.Prime 1487 :=
  Repeated53Levels.prime_of_lucas 1487 5 3 [(2, 1), (743, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 743))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1493 : Nat.Prime 1493 :=
  Repeated53Levels.prime_of_lucas 1493 2 3 [(2, 2), (373, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 373))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1543 : Nat.Prime 1543 :=
  Repeated53Levels.prime_of_lucas 1543 5 3 [(2, 1), (3, 1), (257, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 257))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1559 : Nat.Prime 1559 :=
  Repeated53Levels.prime_of_lucas 1559 19 3 [(2, 1), (19, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1567 : Nat.Prime 1567 :=
  Repeated53Levels.prime_of_lucas 1567 3 3 [(2, 1), (3, 3), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1571 : Nat.Prime 1571 :=
  Repeated53Levels.prime_of_lucas 1571 2 3 [(2, 1), (5, 1), (157, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 157))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1583 : Nat.Prime 1583 :=
  Repeated53Levels.prime_of_lucas 1583 5 3 [(2, 1), (7, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1597 : Nat.Prime 1597 :=
  Repeated53Levels.prime_of_lucas 1597 11 3 [(2, 2), (3, 1), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1601 : Nat.Prime 1601 :=
  Repeated53Levels.prime_of_lucas 1601 3 3 [(2, 6), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1607 : Nat.Prime 1607 :=
  Repeated53Levels.prime_of_lucas 1607 5 3 [(2, 1), (11, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1613 : Nat.Prime 1613 :=
  Repeated53Levels.prime_of_lucas 1613 3 3 [(2, 2), (13, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1621 : Nat.Prime 1621 :=
  Repeated53Levels.prime_of_lucas 1621 2 3 [(2, 2), (3, 4), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1627 : Nat.Prime 1627 :=
  Repeated53Levels.prime_of_lucas 1627 3 3 [(2, 1), (3, 1), (271, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 271))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1637 : Nat.Prime 1637 :=
  Repeated53Levels.prime_of_lucas 1637 2 3 [(2, 2), (409, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 409))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1663 : Nat.Prime 1663 :=
  Repeated53Levels.prime_of_lucas 1663 3 3 [(2, 1), (3, 1), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1667 : Nat.Prime 1667 :=
  Repeated53Levels.prime_of_lucas 1667 2 3 [(2, 1), (7, 2), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1693 : Nat.Prime 1693 :=
  Repeated53Levels.prime_of_lucas 1693 2 3 [(2, 2), (3, 2), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1699 : Nat.Prime 1699 :=
  Repeated53Levels.prime_of_lucas 1699 3 3 [(2, 1), (3, 1), (283, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 283))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1709 : Nat.Prime 1709 :=
  Repeated53Levels.prime_of_lucas 1709 3 3 [(2, 2), (7, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1721 : Nat.Prime 1721 :=
  Repeated53Levels.prime_of_lucas 1721 3 3 [(2, 3), (5, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1723 : Nat.Prime 1723 :=
  Repeated53Levels.prime_of_lucas 1723 3 3 [(2, 1), (3, 1), (7, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1747 : Nat.Prime 1747 :=
  Repeated53Levels.prime_of_lucas 1747 2 3 [(2, 1), (3, 2), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1777 : Nat.Prime 1777 :=
  Repeated53Levels.prime_of_lucas 1777 5 3 [(2, 4), (3, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1787 : Nat.Prime 1787 :=
  Repeated53Levels.prime_of_lucas 1787 2 3 [(2, 1), (19, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1789 : Nat.Prime 1789 :=
  Repeated53Levels.prime_of_lucas 1789 6 3 [(2, 2), (3, 1), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1873 : Nat.Prime 1873 :=
  Repeated53Levels.prime_of_lucas 1873 10 3 [(2, 4), (3, 2), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1879 : Nat.Prime 1879 :=
  Repeated53Levels.prime_of_lucas 1879 6 3 [(2, 1), (3, 1), (313, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 313))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1889 : Nat.Prime 1889 :=
  Repeated53Levels.prime_of_lucas 1889 3 3 [(2, 5), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1907 : Nat.Prime 1907 :=
  Repeated53Levels.prime_of_lucas 1907 2 3 [(2, 1), (953, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 953))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1973 : Nat.Prime 1973 :=
  Repeated53Levels.prime_of_lucas 1973 2 3 [(2, 2), (17, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1987 : Nat.Prime 1987 :=
  Repeated53Levels.prime_of_lucas 1987 2 3 [(2, 1), (3, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 331))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1993 : Nat.Prime 1993 :=
  Repeated53Levels.prime_of_lucas 1993 5 3 [(2, 3), (3, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1997 : Nat.Prime 1997 :=
  Repeated53Levels.prime_of_lucas 1997 2 3 [(2, 2), (499, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 499))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2029 : Nat.Prime 2029 :=
  Repeated53Levels.prime_of_lucas 2029 2 3 [(2, 2), (3, 1), (13, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2039 : Nat.Prime 2039 :=
  Repeated53Levels.prime_of_lucas 2039 7 3 [(2, 1), (1019, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1019)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2053 : Nat.Prime 2053 :=
  Repeated53Levels.prime_of_lucas 2053 2 3 [(2, 2), (3, 3), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2081 : Nat.Prime 2081 :=
  Repeated53Levels.prime_of_lucas 2081 3 3 [(2, 5), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2087 : Nat.Prime 2087 :=
  Repeated53Levels.prime_of_lucas 2087 5 3 [(2, 1), (7, 1), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2111 : Nat.Prime 2111 :=
  Repeated53Levels.prime_of_lucas 2111 7 3 [(2, 1), (5, 1), (211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 211))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2129 : Nat.Prime 2129 :=
  Repeated53Levels.prime_of_lucas 2129 3 3 [(2, 4), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2131 : Nat.Prime 2131 :=
  Repeated53Levels.prime_of_lucas 2131 2 3 [(2, 1), (3, 1), (5, 1), (71, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2137 : Nat.Prime 2137 :=
  Repeated53Levels.prime_of_lucas 2137 10 3 [(2, 3), (3, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 89))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2141 : Nat.Prime 2141 :=
  Repeated53Levels.prime_of_lucas 2141 2 3 [(2, 2), (5, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2143 : Nat.Prime 2143 :=
  Repeated53Levels.prime_of_lucas 2143 3 3 [(2, 1), (3, 2), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2153 : Nat.Prime 2153 :=
  Repeated53Levels.prime_of_lucas 2153 3 3 [(2, 3), (269, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 269))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2161 : Nat.Prime 2161 :=
  Repeated53Levels.prime_of_lucas 2161 23 3 [(2, 4), (3, 3), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2237 : Nat.Prime 2237 :=
  Repeated53Levels.prime_of_lucas 2237 2 3 [(2, 2), (13, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2239 : Nat.Prime 2239 :=
  Repeated53Levels.prime_of_lucas 2239 3 3 [(2, 1), (3, 1), (373, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 373))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2251 : Nat.Prime 2251 :=
  Repeated53Levels.prime_of_lucas 2251 7 3 [(2, 1), (3, 2), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2339 : Nat.Prime 2339 :=
  Repeated53Levels.prime_of_lucas 2339 2 3 [(2, 1), (7, 1), (167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 167))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2393 : Nat.Prime 2393 :=
  Repeated53Levels.prime_of_lucas 2393 3 3 [(2, 3), (13, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2399 : Nat.Prime 2399 :=
  Repeated53Levels.prime_of_lucas 2399 11 3 [(2, 1), (11, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2411 : Nat.Prime 2411 :=
  Repeated53Levels.prime_of_lucas 2411 6 3 [(2, 1), (5, 1), (241, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 241))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2447 : Nat.Prime 2447 :=
  Repeated53Levels.prime_of_lucas 2447 5 3 [(2, 1), (1223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1223)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2459 : Nat.Prime 2459 :=
  Repeated53Levels.prime_of_lucas 2459 2 3 [(2, 1), (1229, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1229)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2467 : Nat.Prime 2467 :=
  Repeated53Levels.prime_of_lucas 2467 2 3 [(2, 1), (3, 2), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2503 : Nat.Prime 2503 :=
  Repeated53Levels.prime_of_lucas 2503 3 3 [(2, 1), (3, 2), (139, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 139))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2521 : Nat.Prime 2521 :=
  Repeated53Levels.prime_of_lucas 2521 17 3 [(2, 3), (3, 2), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2531 : Nat.Prime 2531 :=
  Repeated53Levels.prime_of_lucas 2531 2 3 [(2, 1), (5, 1), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2539 : Nat.Prime 2539 :=
  Repeated53Levels.prime_of_lucas 2539 2 3 [(2, 1), (3, 3), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2543 : Nat.Prime 2543 :=
  Repeated53Levels.prime_of_lucas 2543 5 3 [(2, 1), (31, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2549 : Nat.Prime 2549 :=
  Repeated53Levels.prime_of_lucas 2549 2 3 [(2, 2), (7, 2), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2609 : Nat.Prime 2609 :=
  Repeated53Levels.prime_of_lucas 2609 3 3 [(2, 4), (163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 163))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2617 : Nat.Prime 2617 :=
  Repeated53Levels.prime_of_lucas 2617 5 3 [(2, 3), (3, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2657 : Nat.Prime 2657 :=
  Repeated53Levels.prime_of_lucas 2657 3 3 [(2, 5), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2659 : Nat.Prime 2659 :=
  Repeated53Levels.prime_of_lucas 2659 2 3 [(2, 1), (3, 1), (443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 443))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2663 : Nat.Prime 2663 :=
  Repeated53Levels.prime_of_lucas 2663 5 3 [(2, 1), (11, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2687 : Nat.Prime 2687 :=
  Repeated53Levels.prime_of_lucas 2687 5 3 [(2, 1), (17, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2707 : Nat.Prime 2707 :=
  Repeated53Levels.prime_of_lucas 2707 2 3 [(2, 1), (3, 1), (11, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2713 : Nat.Prime 2713 :=
  Repeated53Levels.prime_of_lucas 2713 5 3 [(2, 3), (3, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2731 : Nat.Prime 2731 :=
  Repeated53Levels.prime_of_lucas 2731 3 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2777 : Nat.Prime 2777 :=
  Repeated53Levels.prime_of_lucas 2777 3 3 [(2, 3), (347, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 347))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2789 : Nat.Prime 2789 :=
  Repeated53Levels.prime_of_lucas 2789 2 3 [(2, 2), (17, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2797 : Nat.Prime 2797 :=
  Repeated53Levels.prime_of_lucas 2797 2 3 [(2, 2), (3, 1), (233, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 233))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2801 : Nat.Prime 2801 :=
  Repeated53Levels.prime_of_lucas 2801 3 3 [(2, 4), (5, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2843 : Nat.Prime 2843 :=
  Repeated53Levels.prime_of_lucas 2843 2 3 [(2, 1), (7, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2879 : Nat.Prime 2879 :=
  Repeated53Levels.prime_of_lucas 2879 7 3 [(2, 1), (1439, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1439)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2887 : Nat.Prime 2887 :=
  Repeated53Levels.prime_of_lucas 2887 5 3 [(2, 1), (3, 1), (13, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2903 : Nat.Prime 2903 :=
  Repeated53Levels.prime_of_lucas 2903 5 3 [(2, 1), (1451, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1451)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2957 : Nat.Prime 2957 :=
  Repeated53Levels.prime_of_lucas 2957 2 3 [(2, 2), (739, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 739))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3001 : Nat.Prime 3001 :=
  Repeated53Levels.prime_of_lucas 3001 14 3 [(2, 3), (3, 1), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3011 : Nat.Prime 3011 :=
  Repeated53Levels.prime_of_lucas 3011 2 3 [(2, 1), (5, 1), (7, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3041 : Nat.Prime 3041 :=
  Repeated53Levels.prime_of_lucas 3041 3 3 [(2, 5), (5, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3049 : Nat.Prime 3049 :=
  Repeated53Levels.prime_of_lucas 3049 11 3 [(2, 3), (3, 1), (127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 127))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3061 : Nat.Prime 3061 :=
  Repeated53Levels.prime_of_lucas 3061 6 3 [(2, 2), (3, 2), (5, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3079 : Nat.Prime 3079 :=
  Repeated53Levels.prime_of_lucas 3079 6 3 [(2, 1), (3, 4), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3121 : Nat.Prime 3121 :=
  Repeated53Levels.prime_of_lucas 3121 7 3 [(2, 4), (3, 1), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3167 : Nat.Prime 3167 :=
  Repeated53Levels.prime_of_lucas 3167 5 3 [(2, 1), (1583, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1583)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3187 : Nat.Prime 3187 :=
  Repeated53Levels.prime_of_lucas 3187 2 3 [(2, 1), (3, 3), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3217 : Nat.Prime 3217 :=
  Repeated53Levels.prime_of_lucas 3217 5 3 [(2, 4), (3, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3251 : Nat.Prime 3251 :=
  Repeated53Levels.prime_of_lucas 3251 6 3 [(2, 1), (5, 3), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3253 : Nat.Prime 3253 :=
  Repeated53Levels.prime_of_lucas 3253 2 3 [(2, 2), (3, 1), (271, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 271))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3259 : Nat.Prime 3259 :=
  Repeated53Levels.prime_of_lucas 3259 3 3 [(2, 1), (3, 2), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 181))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3299 : Nat.Prime 3299 :=
  Repeated53Levels.prime_of_lucas 3299 2 3 [(2, 1), (17, 1), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3313 : Nat.Prime 3313 :=
  Repeated53Levels.prime_of_lucas 3313 10 3 [(2, 4), (3, 2), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3323 : Nat.Prime 3323 :=
  Repeated53Levels.prime_of_lucas 3323 2 3 [(2, 1), (11, 1), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 151))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3329 : Nat.Prime 3329 :=
  Repeated53Levels.prime_of_lucas 3329 3 3 [(2, 8), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3371 : Nat.Prime 3371 :=
  Repeated53Levels.prime_of_lucas 3371 2 3 [(2, 1), (5, 1), (337, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 337))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3373 : Nat.Prime 3373 :=
  Repeated53Levels.prime_of_lucas 3373 5 3 [(2, 2), (3, 1), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 281))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3433 : Nat.Prime 3433 :=
  Repeated53Levels.prime_of_lucas 3433 5 3 [(2, 3), (3, 1), (11, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3461 : Nat.Prime 3461 :=
  Repeated53Levels.prime_of_lucas 3461 2 3 [(2, 2), (5, 1), (173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 173))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3463 : Nat.Prime 3463 :=
  Repeated53Levels.prime_of_lucas 3463 3 3 [(2, 1), (3, 1), (577, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 577))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3527 : Nat.Prime 3527 :=
  Repeated53Levels.prime_of_lucas 3527 5 3 [(2, 1), (41, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3539 : Nat.Prime 3539 :=
  Repeated53Levels.prime_of_lucas 3539 2 3 [(2, 1), (29, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3571 : Nat.Prime 3571 :=
  Repeated53Levels.prime_of_lucas 3571 2 3 [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3581 : Nat.Prime 3581 :=
  Repeated53Levels.prime_of_lucas 3581 2 3 [(2, 2), (5, 1), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 179))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3593 : Nat.Prime 3593 :=
  Repeated53Levels.prime_of_lucas 3593 3 3 [(2, 3), (449, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 449))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3607 : Nat.Prime 3607 :=
  Repeated53Levels.prime_of_lucas 3607 5 3 [(2, 1), (3, 1), (601, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 601))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3617 : Nat.Prime 3617 :=
  Repeated53Levels.prime_of_lucas 3617 3 3 [(2, 5), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3671 : Nat.Prime 3671 :=
  Repeated53Levels.prime_of_lucas 3671 13 3 [(2, 1), (5, 1), (367, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 367))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3691 : Nat.Prime 3691 :=
  Repeated53Levels.prime_of_lucas 3691 2 3 [(2, 1), (3, 2), (5, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3697 : Nat.Prime 3697 :=
  Repeated53Levels.prime_of_lucas 3697 5 3 [(2, 4), (3, 1), (7, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3719 : Nat.Prime 3719 :=
  Repeated53Levels.prime_of_lucas 3719 7 3 [(2, 1), (11, 1), (13, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3733 : Nat.Prime 3733 :=
  Repeated53Levels.prime_of_lucas 3733 2 3 [(2, 2), (3, 1), (311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 311))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3761 : Nat.Prime 3761 :=
  Repeated53Levels.prime_of_lucas 3761 3 3 [(2, 4), (5, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3767 : Nat.Prime 3767 :=
  Repeated53Levels.prime_of_lucas 3767 5 3 [(2, 1), (7, 1), (269, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 269))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3793 : Nat.Prime 3793 :=
  Repeated53Levels.prime_of_lucas 3793 5 3 [(2, 4), (3, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3797 : Nat.Prime 3797 :=
  Repeated53Levels.prime_of_lucas 3797 2 3 [(2, 2), (13, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3821 : Nat.Prime 3821 :=
  Repeated53Levels.prime_of_lucas 3821 3 3 [(2, 2), (5, 1), (191, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 191))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3823 : Nat.Prime 3823 :=
  Repeated53Levels.prime_of_lucas 3823 3 3 [(2, 1), (3, 1), (7, 2), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3833 : Nat.Prime 3833 :=
  Repeated53Levels.prime_of_lucas 3833 3 3 [(2, 3), (479, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 479))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3923 : Nat.Prime 3923 :=
  Repeated53Levels.prime_of_lucas 3923 2 3 [(2, 1), (37, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3943 : Nat.Prime 3943 :=
  Repeated53Levels.prime_of_lucas 3943 3 3 [(2, 1), (3, 3), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3947 : Nat.Prime 3947 :=
  Repeated53Levels.prime_of_lucas 3947 2 3 [(2, 1), (1973, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1973)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3967 : Nat.Prime 3967 :=
  Repeated53Levels.prime_of_lucas 3967 6 3 [(2, 1), (3, 1), (661, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 661))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4019 : Nat.Prime 4019 :=
  Repeated53Levels.prime_of_lucas 4019 2 3 [(2, 1), (7, 2), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4021 : Nat.Prime 4021 :=
  Repeated53Levels.prime_of_lucas 4021 2 3 [(2, 2), (3, 1), (5, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4049 : Nat.Prime 4049 :=
  Repeated53Levels.prime_of_lucas 4049 3 3 [(2, 4), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4073 : Nat.Prime 4073 :=
  Repeated53Levels.prime_of_lucas 4073 3 3 [(2, 3), (509, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 509))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4079 : Nat.Prime 4079 :=
  Repeated53Levels.prime_of_lucas 4079 11 3 [(2, 1), (2039, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2039)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4093 : Nat.Prime 4093 :=
  Repeated53Levels.prime_of_lucas 4093 2 3 [(2, 2), (3, 1), (11, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4099 : Nat.Prime 4099 :=
  Repeated53Levels.prime_of_lucas 4099 2 4 [(2, 1), (3, 1), (683, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 683))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4111 : Nat.Prime 4111 :=
  Repeated53Levels.prime_of_lucas 4111 12 4 [(2, 1), (3, 1), (5, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4177 : Nat.Prime 4177 :=
  Repeated53Levels.prime_of_lucas 4177 5 4 [(2, 4), (3, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4231 : Nat.Prime 4231 :=
  Repeated53Levels.prime_of_lucas 4231 3 4 [(2, 1), (3, 2), (5, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4259 : Nat.Prime 4259 :=
  Repeated53Levels.prime_of_lucas 4259 2 4 [(2, 1), (2129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2129)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4273 : Nat.Prime 4273 :=
  Repeated53Levels.prime_of_lucas 4273 5 4 [(2, 4), (3, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 89))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4283 : Nat.Prime 4283 :=
  Repeated53Levels.prime_of_lucas 4283 2 4 [(2, 1), (2141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2141)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4289 : Nat.Prime 4289 :=
  Repeated53Levels.prime_of_lucas 4289 3 4 [(2, 6), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4373 : Nat.Prime 4373 :=
  Repeated53Levels.prime_of_lucas 4373 2 4 [(2, 2), (1093, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1093)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4397 : Nat.Prime 4397 :=
  Repeated53Levels.prime_of_lucas 4397 2 4 [(2, 2), (7, 1), (157, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 157))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4423 : Nat.Prime 4423 :=
  Repeated53Levels.prime_of_lucas 4423 3 4 [(2, 1), (3, 1), (11, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4457 : Nat.Prime 4457 :=
  Repeated53Levels.prime_of_lucas 4457 3 4 [(2, 3), (557, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 557))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4481 : Nat.Prime 4481 :=
  Repeated53Levels.prime_of_lucas 4481 3 4 [(2, 7), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4493 : Nat.Prime 4493 :=
  Repeated53Levels.prime_of_lucas 4493 2 4 [(2, 2), (1123, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1123)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4507 : Nat.Prime 4507 :=
  Repeated53Levels.prime_of_lucas 4507 2 4 [(2, 1), (3, 1), (751, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 751))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4517 : Nat.Prime 4517 :=
  Repeated53Levels.prime_of_lucas 4517 2 4 [(2, 2), (1129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1129)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4519 : Nat.Prime 4519 :=
  Repeated53Levels.prime_of_lucas 4519 3 4 [(2, 1), (3, 2), (251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 251))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4583 : Nat.Prime 4583 :=
  Repeated53Levels.prime_of_lucas 4583 5 4 [(2, 1), (29, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4603 : Nat.Prime 4603 :=
  Repeated53Levels.prime_of_lucas 4603 2 4 [(2, 1), (3, 1), (13, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4621 : Nat.Prime 4621 :=
  Repeated53Levels.prime_of_lucas 4621 2 4 [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4643 : Nat.Prime 4643 :=
  Repeated53Levels.prime_of_lucas 4643 5 4 [(2, 1), (11, 1), (211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 211))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4649 : Nat.Prime 4649 :=
  Repeated53Levels.prime_of_lucas 4649 3 4 [(2, 3), (7, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4759 : Nat.Prime 4759 :=
  Repeated53Levels.prime_of_lucas 4759 3 4 [(2, 1), (3, 1), (13, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4787 : Nat.Prime 4787 :=
  Repeated53Levels.prime_of_lucas 4787 2 4 [(2, 1), (2393, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2393)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4801 : Nat.Prime 4801 :=
  Repeated53Levels.prime_of_lucas 4801 7 4 [(2, 6), (3, 1), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4813 : Nat.Prime 4813 :=
  Repeated53Levels.prime_of_lucas 4813 2 4 [(2, 2), (3, 1), (401, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 401))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4817 : Nat.Prime 4817 :=
  Repeated53Levels.prime_of_lucas 4817 3 4 [(2, 4), (7, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4861 : Nat.Prime 4861 :=
  Repeated53Levels.prime_of_lucas 4861 11 4 [(2, 2), (3, 5), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4871 : Nat.Prime 4871 :=
  Repeated53Levels.prime_of_lucas 4871 11 4 [(2, 1), (5, 1), (487, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 487))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4889 : Nat.Prime 4889 :=
  Repeated53Levels.prime_of_lucas 4889 3 4 [(2, 3), (13, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4987 : Nat.Prime 4987 :=
  Repeated53Levels.prime_of_lucas 4987 2 4 [(2, 1), (3, 2), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4999 : Nat.Prime 4999 :=
  Repeated53Levels.prime_of_lucas 4999 3 4 [(2, 1), (3, 1), (7, 2), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5197 : Nat.Prime 5197 :=
  Repeated53Levels.prime_of_lucas 5197 7 4 [(2, 2), (3, 1), (433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 433))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5333 : Nat.Prime 5333 :=
  Repeated53Levels.prime_of_lucas 5333 2 4 [(2, 2), (31, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5393 : Nat.Prime 5393 :=
  Repeated53Levels.prime_of_lucas 5393 3 4 [(2, 4), (337, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 337))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5531 : Nat.Prime 5531 :=
  Repeated53Levels.prime_of_lucas 5531 10 4 [(2, 1), (5, 1), (7, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5651 : Nat.Prime 5651 :=
  Repeated53Levels.prime_of_lucas 5651 2 4 [(2, 1), (5, 2), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5807 : Nat.Prime 5807 :=
  Repeated53Levels.prime_of_lucas 5807 5 4 [(2, 1), (2903, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2903)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6173 : Nat.Prime 6173 :=
  Repeated53Levels.prime_of_lucas 6173 2 4 [(2, 2), (1543, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1543)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6367 : Nat.Prime 6367 :=
  Repeated53Levels.prime_of_lucas 6367 3 4 [(2, 1), (3, 1), (1061, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1061)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6581 : Nat.Prime 6581 :=
  Repeated53Levels.prime_of_lucas 6581 14 4 [(2, 2), (5, 1), (7, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6659 : Nat.Prime 6659 :=
  Repeated53Levels.prime_of_lucas 6659 2 4 [(2, 1), (3329, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3329)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6791 : Nat.Prime 6791 :=
  Repeated53Levels.prime_of_lucas 6791 7 4 [(2, 1), (5, 1), (7, 1), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_7127 : Nat.Prime 7127 :=
  Repeated53Levels.prime_of_lucas 7127 5 4 [(2, 1), (7, 1), (509, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 509))
    (by decide +kernel) (by decide +kernel)

private theorem prime_7867 : Nat.Prime 7867 :=
  Repeated53Levels.prime_of_lucas 7867 3 4 [(2, 1), (3, 2), (19, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_7949 : Nat.Prime 7949 :=
  Repeated53Levels.prime_of_lucas 7949 2 4 [(2, 2), (1987, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1987)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8273 : Nat.Prime 8273 :=
  Repeated53Levels.prime_of_lucas 8273 3 4 [(2, 4), (11, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8501 : Nat.Prime 8501 :=
  Repeated53Levels.prime_of_lucas 8501 7 4 [(2, 2), (5, 3), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_10211 : Nat.Prime 10211 :=
  Repeated53Levels.prime_of_lucas 10211 6 4 [(2, 1), (5, 1), (1021, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_1021)
    (by decide +kernel) (by decide +kernel)

private theorem prime_10729 : Nat.Prime 10729 :=
  Repeated53Levels.prime_of_lucas 10729 7 4 [(2, 3), (3, 2), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

private theorem prime_10789 : Nat.Prime 10789 :=
  Repeated53Levels.prime_of_lucas 10789 2 4 [(2, 2), (3, 1), (29, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12197 : Nat.Prime 12197 :=
  Repeated53Levels.prime_of_lucas 12197 2 4 [(2, 2), (3049, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3049)
    (by decide +kernel) (by decide +kernel)

private theorem prime_12743 : Nat.Prime 12743 :=
  Repeated53Levels.prime_of_lucas 12743 5 4 [(2, 1), (23, 1), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12841 : Nat.Prime 12841 :=
  Repeated53Levels.prime_of_lucas 12841 21 4 [(2, 3), (3, 1), (5, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_13903 : Nat.Prime 13903 :=
  Repeated53Levels.prime_of_lucas 13903 3 4 [(2, 1), (3, 1), (7, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 331))
    (by decide +kernel) (by decide +kernel)

private theorem prime_14221 : Nat.Prime 14221 :=
  Repeated53Levels.prime_of_lucas 14221 2 4 [(2, 2), (3, 2), (5, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_14683 : Nat.Prime 14683 :=
  Repeated53Levels.prime_of_lucas 14683 3 4 [(2, 1), (3, 1), (2447, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2447)
    (by decide +kernel) (by decide +kernel)

private theorem prime_14723 : Nat.Prime 14723 :=
  Repeated53Levels.prime_of_lucas 14723 2 4 [(2, 1), (17, 1), (433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 433))
    (by decide +kernel) (by decide +kernel)

private theorem prime_15259 : Nat.Prime 15259 :=
  Repeated53Levels.prime_of_lucas 15259 2 4 [(2, 1), (3, 1), (2543, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2543)
    (by decide +kernel) (by decide +kernel)

private theorem prime_15377 : Nat.Prime 15377 :=
  Repeated53Levels.prime_of_lucas 15377 3 4 [(2, 4), (31, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem prime_16061 : Nat.Prime 16061 :=
  Repeated53Levels.prime_of_lucas 16061 12 4 [(2, 2), (5, 1), (11, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_16301 : Nat.Prime 16301 :=
  Repeated53Levels.prime_of_lucas 16301 2 4 [(2, 2), (5, 2), (163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 163))
    (by decide +kernel) (by decide +kernel)

private theorem prime_18199 : Nat.Prime 18199 :=
  Repeated53Levels.prime_of_lucas 18199 11 4 [(2, 1), (3, 3), (337, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 337))
    (by decide +kernel) (by decide +kernel)

private theorem prime_20089 : Nat.Prime 20089 :=
  Repeated53Levels.prime_of_lucas 20089 7 4 [(2, 3), (3, 4), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem prime_21521 : Nat.Prime 21521 :=
  Repeated53Levels.prime_of_lucas 21521 3 4 [(2, 4), (5, 1), (269, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 269))
    (by decide +kernel) (by decide +kernel)

private theorem prime_22483 : Nat.Prime 22483 :=
  Repeated53Levels.prime_of_lucas 22483 2 4 [(2, 1), (3, 2), (1249, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1249)
    (by decide +kernel) (by decide +kernel)

private theorem prime_25703 : Nat.Prime 25703 :=
  Repeated53Levels.prime_of_lucas 25703 5 4 [(2, 1), (71, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 181))
    (by decide +kernel) (by decide +kernel)

private theorem prime_28111 : Nat.Prime 28111 :=
  Repeated53Levels.prime_of_lucas 28111 3 4 [(2, 1), (3, 1), (5, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem prime_28619 : Nat.Prime 28619 :=
  Repeated53Levels.prime_of_lucas 28619 2 4 [(2, 1), (41, 1), (349, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 349))
    (by decide +kernel) (by decide +kernel)

private theorem prime_28649 : Nat.Prime 28649 :=
  Repeated53Levels.prime_of_lucas 28649 3 4 [(2, 3), (3581, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3581)
    (by decide +kernel) (by decide +kernel)

private theorem prime_29863 : Nat.Prime 29863 :=
  Repeated53Levels.prime_of_lucas 29863 10 4 [(2, 1), (3, 3), (7, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_30689 : Nat.Prime 30689 :=
  Repeated53Levels.prime_of_lucas 30689 3 4 [(2, 5), (7, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_31469 : Nat.Prime 31469 :=
  Repeated53Levels.prime_of_lucas 31469 2 4 [(2, 2), (7867, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_7867)
    (by decide +kernel) (by decide +kernel)

private theorem prime_32371 : Nat.Prime 32371 :=
  Repeated53Levels.prime_of_lucas 32371 2 4 [(2, 1), (3, 1), (5, 1), (13, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

private theorem prime_32603 : Nat.Prime 32603 :=
  Repeated53Levels.prime_of_lucas 32603 2 4 [(2, 1), (16301, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_16301)
    (by decide +kernel) (by decide +kernel)

private theorem prime_32887 : Nat.Prime 32887 :=
  Repeated53Levels.prime_of_lucas 32887 3 4 [(2, 1), (3, 4), (7, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_33721 : Nat.Prime 33721 :=
  Repeated53Levels.prime_of_lucas 33721 11 4 [(2, 3), (3, 1), (5, 1), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 281))
    (by decide +kernel) (by decide +kernel)

private theorem prime_34631 : Nat.Prime 34631 :=
  Repeated53Levels.prime_of_lucas 34631 7 4 [(2, 1), (5, 1), (3463, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_3463)
    (by decide +kernel) (by decide +kernel)

private theorem prime_34841 : Nat.Prime 34841 :=
  Repeated53Levels.prime_of_lucas 34841 3 4 [(2, 3), (5, 1), (13, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_37423 : Nat.Prime 37423 :=
  Repeated53Levels.prime_of_lucas 37423 6 4 [(2, 1), (3, 5), (7, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_38677 : Nat.Prime 38677 :=
  Repeated53Levels.prime_of_lucas 38677 5 4 [(2, 2), (3, 1), (11, 1), (293, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 293))
    (by decide +kernel) (by decide +kernel)

private theorem prime_45233 : Nat.Prime 45233 :=
  Repeated53Levels.prime_of_lucas 45233 3 4 [(2, 4), (11, 1), (257, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 257))
    (by decide +kernel) (by decide +kernel)

private theorem prime_45817 : Nat.Prime 45817 :=
  Repeated53Levels.prime_of_lucas 45817 5 4 [(2, 3), (3, 1), (23, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

private theorem prime_45953 : Nat.Prime 45953 :=
  Repeated53Levels.prime_of_lucas 45953 3 4 [(2, 7), (359, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 359))
    (by decide +kernel) (by decide +kernel)

private theorem prime_50993 : Nat.Prime 50993 :=
  Repeated53Levels.prime_of_lucas 50993 3 4 [(2, 4), (3187, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3187)
    (by decide +kernel) (by decide +kernel)

private theorem prime_51787 : Nat.Prime 51787 :=
  Repeated53Levels.prime_of_lucas 51787 3 4 [(2, 1), (3, 3), (7, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_51971 : Nat.Prime 51971 :=
  Repeated53Levels.prime_of_lucas 51971 2 4 [(2, 1), (5, 1), (5197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_5197)
    (by decide +kernel) (by decide +kernel)

private theorem prime_57203 : Nat.Prime 57203 :=
  Repeated53Levels.prime_of_lucas 57203 2 4 [(2, 1), (37, 1), (773, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 773))
    (by decide +kernel) (by decide +kernel)

private theorem prime_57839 : Nat.Prime 57839 :=
  Repeated53Levels.prime_of_lucas 57839 11 4 [(2, 1), (11, 2), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 239))
    (by decide +kernel) (by decide +kernel)

private theorem prime_61379 : Nat.Prime 61379 :=
  Repeated53Levels.prime_of_lucas 61379 2 4 [(2, 1), (30689, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_30689)
    (by decide +kernel) (by decide +kernel)

private theorem prime_62549 : Nat.Prime 62549 :=
  Repeated53Levels.prime_of_lucas 62549 2 4 [(2, 2), (19, 1), (823, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 823))
    (by decide +kernel) (by decide +kernel)

private theorem prime_62903 : Nat.Prime 62903 :=
  Repeated53Levels.prime_of_lucas 62903 5 4 [(2, 1), (7, 1), (4493, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_4493)
    (by decide +kernel) (by decide +kernel)

private theorem prime_65809 : Nat.Prime 65809 :=
  Repeated53Levels.prime_of_lucas 65809 11 5 [(2, 4), (3, 2), (457, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 457))
    (by decide +kernel) (by decide +kernel)

private theorem prime_71809 : Nat.Prime 71809 :=
  Repeated53Levels.prime_of_lucas 71809 7 5 [(2, 7), (3, 1), (11, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_77699 : Nat.Prime 77699 :=
  Repeated53Levels.prime_of_lucas 77699 2 5 [(2, 1), (53, 1), (733, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 53)
      · exact (by norm_num : Nat.Prime 733))
    (by decide +kernel) (by decide +kernel)

private theorem prime_79399 : Nat.Prime 79399 :=
  Repeated53Levels.prime_of_lucas 79399 3 5 [(2, 1), (3, 2), (11, 1), (401, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 401))
    (by decide +kernel) (by decide +kernel)

private theorem prime_83969 : Nat.Prime 83969 :=
  Repeated53Levels.prime_of_lucas 83969 3 5 [(2, 11), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_88339 : Nat.Prime 88339 :=
  Repeated53Levels.prime_of_lucas 88339 3 5 [(2, 1), (3, 1), (14723, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_14723)
    (by decide +kernel) (by decide +kernel)

private theorem prime_92243 : Nat.Prime 92243 :=
  Repeated53Levels.prime_of_lucas 92243 2 5 [(2, 1), (17, 1), (2713, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_2713)
    (by decide +kernel) (by decide +kernel)

private theorem prime_96337 : Nat.Prime 96337 :=
  Repeated53Levels.prime_of_lucas 96337 5 5 [(2, 4), (3, 3), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 223))
    (by decide +kernel) (by decide +kernel)

private theorem prime_109139 : Nat.Prime 109139 :=
  Repeated53Levels.prime_of_lucas 109139 2 5 [(2, 1), (197, 1), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 197)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem prime_114407 : Nat.Prime 114407 :=
  Repeated53Levels.prime_of_lucas 114407 5 5 [(2, 1), (57203, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_57203)
    (by decide +kernel) (by decide +kernel)

private theorem prime_115679 : Nat.Prime 115679 :=
  Repeated53Levels.prime_of_lucas 115679 7 5 [(2, 1), (57839, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_57839)
    (by decide +kernel) (by decide +kernel)

private theorem prime_119099 : Nat.Prime 119099 :=
  Repeated53Levels.prime_of_lucas 119099 2 5 [(2, 1), (7, 1), (47, 1), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 181))
    (by decide +kernel) (by decide +kernel)

private theorem prime_119849 : Nat.Prime 119849 :=
  Repeated53Levels.prime_of_lucas 119849 3 5 [(2, 3), (71, 1), (211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 211))
    (by decide +kernel) (by decide +kernel)

private theorem prime_122777 : Nat.Prime 122777 :=
  Repeated53Levels.prime_of_lucas 122777 3 5 [(2, 3), (103, 1), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 103)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

private theorem prime_133327 : Nat.Prime 133327 :=
  Repeated53Levels.prime_of_lucas 133327 3 5 [(2, 1), (3, 4), (823, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 823))
    (by decide +kernel) (by decide +kernel)

private theorem prime_148061 : Nat.Prime 148061 :=
  Repeated53Levels.prime_of_lucas 148061 2 5 [(2, 2), (5, 1), (11, 1), (673, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 673))
    (by decide +kernel) (by decide +kernel)

private theorem prime_167621 : Nat.Prime 167621 :=
  Repeated53Levels.prime_of_lucas 167621 3 5 [(2, 2), (5, 1), (17, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_172069 : Nat.Prime 172069 :=
  Repeated53Levels.prime_of_lucas 172069 2 5 [(2, 2), (3, 1), (13, 1), (1103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1103)
    (by decide +kernel) (by decide +kernel)

private theorem prime_175069 : Nat.Prime 175069 :=
  Repeated53Levels.prime_of_lucas 175069 2 5 [(2, 2), (3, 3), (1621, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1621)
    (by decide +kernel) (by decide +kernel)

private theorem prime_184487 : Nat.Prime 184487 :=
  Repeated53Levels.prime_of_lucas 184487 5 5 [(2, 1), (92243, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_92243)
    (by decide +kernel) (by decide +kernel)

private theorem prime_201401 : Nat.Prime 201401 :=
  Repeated53Levels.prime_of_lucas 201401 3 5 [(2, 3), (5, 2), (19, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private theorem prime_202327 : Nat.Prime 202327 :=
  Repeated53Levels.prime_of_lucas 202327 3 5 [(2, 1), (3, 1), (33721, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_33721)
    (by decide +kernel) (by decide +kernel)

private theorem prime_218623 : Nat.Prime 218623 :=
  Repeated53Levels.prime_of_lucas 218623 5 5 [(2, 1), (3, 1), (83, 1), (439, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 83)
      · exact (by norm_num : Nat.Prime 439))
    (by decide +kernel) (by decide +kernel)

private theorem prime_222199 : Nat.Prime 222199 :=
  Repeated53Levels.prime_of_lucas 222199 3 5 [(2, 1), (3, 1), (29, 1), (1277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_1277)
    (by decide +kernel) (by decide +kernel)

private theorem prime_226817 : Nat.Prime 226817 :=
  Repeated53Levels.prime_of_lucas 226817 3 5 [(2, 9), (443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 443))
    (by decide +kernel) (by decide +kernel)

private theorem prime_229247 : Nat.Prime 229247 :=
  Repeated53Levels.prime_of_lucas 229247 5 5 [(2, 1), (83, 1), (1381, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 83)
      · exact prime_1381)
    (by decide +kernel) (by decide +kernel)

private theorem prime_229799 : Nat.Prime 229799 :=
  Repeated53Levels.prime_of_lucas 229799 11 5 [(2, 1), (89, 1), (1291, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 89)
      · exact prime_1291)
    (by decide +kernel) (by decide +kernel)

private theorem prime_231359 : Nat.Prime 231359 :=
  Repeated53Levels.prime_of_lucas 231359 7 5 [(2, 1), (115679, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_115679)
    (by decide +kernel) (by decide +kernel)

private theorem prime_239699 : Nat.Prime 239699 :=
  Repeated53Levels.prime_of_lucas 239699 2 5 [(2, 1), (119849, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_119849)
    (by decide +kernel) (by decide +kernel)

private theorem prime_258637 : Nat.Prime 258637 :=
  Repeated53Levels.prime_of_lucas 258637 2 5 [(2, 2), (3, 1), (7, 1), (3079, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_3079)
    (by decide +kernel) (by decide +kernel)

private theorem prime_280337 : Nat.Prime 280337 :=
  Repeated53Levels.prime_of_lucas 280337 3 5 [(2, 4), (7, 1), (2503, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_2503)
    (by decide +kernel) (by decide +kernel)

private theorem prime_298631 : Nat.Prime 298631 :=
  Repeated53Levels.prime_of_lucas 298631 11 5 [(2, 1), (5, 1), (29863, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_29863)
    (by decide +kernel) (by decide +kernel)

private theorem prime_322327 : Nat.Prime 322327 :=
  Repeated53Levels.prime_of_lucas 322327 5 5 [(2, 1), (3, 3), (47, 1), (127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 127))
    (by decide +kernel) (by decide +kernel)

private theorem prime_358901 : Nat.Prime 358901 :=
  Repeated53Levels.prime_of_lucas 358901 2 5 [(2, 2), (5, 2), (37, 1), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_359549 : Nat.Prime 359549 :=
  Repeated53Levels.prime_of_lucas 359549 2 5 [(2, 2), (7, 1), (12841, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_12841)
    (by decide +kernel) (by decide +kernel)

private theorem prime_388183 : Nat.Prime 388183 :=
  Repeated53Levels.prime_of_lucas 388183 3 5 [(2, 1), (3, 1), (31, 1), (2087, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_2087)
    (by decide +kernel) (by decide +kernel)

private theorem prime_443851 : Nat.Prime 443851 :=
  Repeated53Levels.prime_of_lucas 443851 3 5 [(2, 1), (3, 1), (5, 2), (11, 1), (269, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 269))
    (by decide +kernel) (by decide +kernel)

private theorem prime_510233 : Nat.Prime 510233 :=
  Repeated53Levels.prime_of_lucas 510233 3 5 [(2, 3), (23, 1), (47, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_525379 : Nat.Prime 525379 :=
  Repeated53Levels.prime_of_lucas 525379 2 5 [(2, 1), (3, 1), (7, 2), (1787, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_1787)
    (by decide +kernel) (by decide +kernel)

private theorem prime_526193 : Nat.Prime 526193 :=
  Repeated53Levels.prime_of_lucas 526193 3 5 [(2, 4), (32887, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_32887)
    (by decide +kernel) (by decide +kernel)

private theorem prime_539323 : Nat.Prime 539323 :=
  Repeated53Levels.prime_of_lucas 539323 2 5 [(2, 1), (3, 1), (7, 1), (12841, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_12841)
    (by decide +kernel) (by decide +kernel)

private theorem prime_588241 : Nat.Prime 588241 :=
  Repeated53Levels.prime_of_lucas 588241 7 5 [(2, 4), (3, 2), (5, 1), (19, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_595951 : Nat.Prime 595951 :=
  Repeated53Levels.prime_of_lucas 595951 6 5 [(2, 1), (3, 1), (5, 2), (29, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_633263 : Nat.Prime 633263 :=
  Repeated53Levels.prime_of_lucas 633263 5 5 [(2, 1), (7, 1), (45233, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_45233)
    (by decide +kernel) (by decide +kernel)

private theorem prime_670627 : Nat.Prime 670627 :=
  Repeated53Levels.prime_of_lucas 670627 5 5 [(2, 1), (3, 3), (11, 1), (1129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1129)
    (by decide +kernel) (by decide +kernel)

private theorem prime_688277 : Nat.Prime 688277 :=
  Repeated53Levels.prime_of_lucas 688277 2 5 [(2, 2), (172069, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_172069)
    (by decide +kernel) (by decide +kernel)

private theorem prime_801337 : Nat.Prime 801337 :=
  Repeated53Levels.prime_of_lucas 801337 5 5 [(2, 3), (3, 1), (173, 1), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 173)
      · exact (by norm_num : Nat.Prime 193))
    (by decide +kernel) (by decide +kernel)

private theorem prime_847901 : Nat.Prime 847901 :=
  Repeated53Levels.prime_of_lucas 847901 3 5 [(2, 2), (5, 2), (61, 1), (139, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 139))
    (by decide +kernel) (by decide +kernel)

private theorem prime_870967 : Nat.Prime 870967 :=
  Repeated53Levels.prime_of_lucas 870967 3 5 [(2, 1), (3, 3), (127, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 127))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1106923 : Nat.Prime 1106923 :=
  Repeated53Levels.prime_of_lucas 1106923 2 6 [(2, 1), (3, 1), (184487, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_184487)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1119227 : Nat.Prime 1119227 :=
  Repeated53Levels.prime_of_lucas 1119227 2 6 [(2, 1), (23, 1), (29, 1), (839, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 839))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1188409 : Nat.Prime 1188409 :=
  Repeated53Levels.prime_of_lucas 1188409 14 6 [(2, 3), (3, 1), (13, 2), (293, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 293))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1561589 : Nat.Prime 1561589 :=
  Repeated53Levels.prime_of_lucas 1561589 2 6 [(2, 2), (7, 1), (43, 1), (1297, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43)
      · exact prime_1297)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1632179 : Nat.Prime 1632179 :=
  Repeated53Levels.prime_of_lucas 1632179 2 6 [(2, 1), (29, 1), (107, 1), (263, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 107)
      · exact (by norm_num : Nat.Prime 263))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1832681 : Nat.Prime 1832681 :=
  Repeated53Levels.prime_of_lucas 1832681 3 6 [(2, 3), (5, 1), (45817, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_45817)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2011019 : Nat.Prime 2011019 :=
  Repeated53Levels.prime_of_lucas 2011019 2 6 [(2, 1), (151, 1), (6659, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 151)
      · exact prime_6659)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2059327 : Nat.Prime 2059327 :=
  Repeated53Levels.prime_of_lucas 2059327 6 6 [(2, 1), (3, 2), (114407, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_114407)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2157293 : Nat.Prime 2157293 :=
  Repeated53Levels.prime_of_lucas 2157293 2 6 [(2, 2), (539323, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_539323)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2528791 : Nat.Prime 2528791 :=
  Repeated53Levels.prime_of_lucas 2528791 3 6 [(2, 1), (3, 1), (5, 1), (11, 1), (79, 1), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 79)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2663107 : Nat.Prime 2663107 :=
  Repeated53Levels.prime_of_lucas 2663107 2 6 [(2, 1), (3, 1), (443851, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_443851)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3114299 : Nat.Prime 3114299 :=
  Repeated53Levels.prime_of_lucas 3114299 2 6 [(2, 1), (11, 2), (17, 1), (757, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 757))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3431327 : Nat.Prime 3431327 :=
  Repeated53Levels.prime_of_lucas 3431327 5 6 [(2, 1), (53, 1), (32371, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 53)
      · exact prime_32371)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3527023 : Nat.Prime 3527023 :=
  Repeated53Levels.prime_of_lucas 3527023 3 6 [(2, 1), (3, 1), (109, 1), (5393, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 109)
      · exact prime_5393)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3586777 : Nat.Prime 3586777 :=
  Repeated53Levels.prime_of_lucas 3586777 5 6 [(2, 3), (3, 1), (199, 1), (751, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 199)
      · exact (by norm_num : Nat.Prime 751))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4009669 : Nat.Prime 4009669 :=
  Repeated53Levels.prime_of_lucas 4009669 7 6 [(2, 2), (3, 1), (13, 1), (25703, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_25703)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4165633 : Nat.Prime 4165633 :=
  Repeated53Levels.prime_of_lucas 4165633 5 6 [(2, 12), (3, 2), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4314587 : Nat.Prime 4314587 :=
  Repeated53Levels.prime_of_lucas 4314587 2 6 [(2, 1), (2157293, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2157293)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4369529 : Nat.Prime 4369529 :=
  Repeated53Levels.prime_of_lucas 4369529 3 6 [(2, 3), (317, 1), (1723, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 317)
      · exact prime_1723)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4437523 : Nat.Prime 4437523 :=
  Repeated53Levels.prime_of_lucas 4437523 3 6 [(2, 1), (3, 2), (29, 1), (8501, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_8501)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4536341 : Nat.Prime 4536341 :=
  Repeated53Levels.prime_of_lucas 4536341 3 6 [(2, 2), (5, 1), (226817, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_226817)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4715611 : Nat.Prime 4715611 :=
  Repeated53Levels.prime_of_lucas 4715611 3 6 [(2, 1), (3, 1), (5, 1), (19, 1), (8273, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_8273)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5474213 : Nat.Prime 5474213 :=
  Repeated53Levels.prime_of_lucas 5474213 2 6 [(2, 2), (89, 1), (15377, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 89)
      · exact prime_15377)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5973889 : Nat.Prime 5973889 :=
  Repeated53Levels.prime_of_lucas 5973889 31 6 [(2, 7), (3, 1), (47, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 331))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8186933 : Nat.Prime 8186933 :=
  Repeated53Levels.prime_of_lucas 8186933 2 6 [(2, 2), (13, 1), (29, 1), (61, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 89))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8237309 : Nat.Prime 8237309 :=
  Repeated53Levels.prime_of_lucas 8237309 2 6 [(2, 2), (2059327, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2059327)
    (by decide +kernel) (by decide +kernel)

private theorem prime_9532687 : Nat.Prime 9532687 :=
  Repeated53Levels.prime_of_lucas 9532687 3 6 [(2, 1), (3, 1), (31, 1), (53, 1), (967, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 53)
      · exact (by norm_num : Nat.Prime 967))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9742217 : Nat.Prime 9742217 :=
  Repeated53Levels.prime_of_lucas 9742217 3 6 [(2, 3), (11, 1), (149, 1), (743, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 149)
      · exact (by norm_num : Nat.Prime 743))
    (by decide +kernel) (by decide +kernel)

private theorem prime_10579061 : Nat.Prime 10579061 :=
  Repeated53Levels.prime_of_lucas 10579061 2 6 [(2, 2), (5, 1), (31, 1), (113, 1), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 113)
      · exact (by norm_num : Nat.Prime 151))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11002363 : Nat.Prime 11002363 :=
  Repeated53Levels.prime_of_lucas 11002363 2 6 [(2, 1), (3, 1), (7, 2), (37423, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_37423)
    (by decide +kernel) (by decide +kernel)

private theorem prime_11651611 : Nat.Prime 11651611 :=
  Repeated53Levels.prime_of_lucas 11651611 10 6 [(2, 1), (3, 1), (5, 1), (61, 1), (6367, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 61)
      · exact prime_6367)
    (by decide +kernel) (by decide +kernel)

private theorem prime_11734967 : Nat.Prime 11734967 :=
  Repeated53Levels.prime_of_lucas 11734967 5 6 [(2, 1), (29, 1), (202327, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_202327)
    (by decide +kernel) (by decide +kernel)

private theorem prime_11904187 : Nat.Prime 11904187 :=
  Repeated53Levels.prime_of_lucas 11904187 5 6 [(2, 1), (3, 1), (7, 1), (31, 1), (41, 1), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 223))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12616993 : Nat.Prime 12616993 :=
  Repeated53Levels.prime_of_lucas 12616993 15 6 [(2, 5), (3, 3), (17, 1), (859, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 859))
    (by decide +kernel) (by decide +kernel)

private theorem prime_18438311 : Nat.Prime 18438311 :=
  Repeated53Levels.prime_of_lucas 18438311 22 7 [(2, 1), (5, 1), (11, 1), (167621, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_167621)
    (by decide +kernel) (by decide +kernel)

private theorem prime_24993799 : Nat.Prime 24993799 :=
  Repeated53Levels.prime_of_lucas 24993799 3 7 [(2, 1), (3, 1), (4165633, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4165633)
    (by decide +kernel) (by decide +kernel)

private theorem prime_26631071 : Nat.Prime 26631071 :=
  Repeated53Levels.prime_of_lucas 26631071 17 7 [(2, 1), (5, 1), (2663107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_2663107)
    (by decide +kernel) (by decide +kernel)

private theorem prime_27467459 : Nat.Prime 27467459 :=
  Repeated53Levels.prime_of_lucas 27467459 2 7 [(2, 1), (41, 1), (47, 1), (7127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_7127)
    (by decide +kernel) (by decide +kernel)

private theorem prime_27474053 : Nat.Prime 27474053 :=
  Repeated53Levels.prime_of_lucas 27474053 3 7 [(2, 2), (23, 1), (298631, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_298631)
    (by decide +kernel) (by decide +kernel)

private theorem prime_29805163 : Nat.Prime 29805163 :=
  Repeated53Levels.prime_of_lucas 29805163 2 7 [(2, 1), (3, 1), (463, 1), (10729, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 463)
      · exact prime_10729)
    (by decide +kernel) (by decide +kernel)

private theorem prime_36946361 : Nat.Prime 36946361 :=
  Repeated53Levels.prime_of_lucas 36946361 3 7 [(2, 3), (5, 1), (11, 1), (83969, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_83969)
    (by decide +kernel) (by decide +kernel)

private theorem prime_44252863 : Nat.Prime 44252863 :=
  Repeated53Levels.prime_of_lucas 44252863 3 7 [(2, 1), (3, 1), (19, 1), (388183, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_388183)
    (by decide +kernel) (by decide +kernel)

private theorem prime_44375231 : Nat.Prime 44375231 :=
  Repeated53Levels.prime_of_lucas 44375231 17 7 [(2, 1), (5, 1), (4437523, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_4437523)
    (by decide +kernel) (by decide +kernel)

private theorem prime_47740963 : Nat.Prime 47740963 :=
  Repeated53Levels.prime_of_lucas 47740963 2 7 [(2, 1), (3, 1), (23, 1), (457, 1), (757, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 457)
      · exact (by norm_num : Nat.Prime 757))
    (by decide +kernel) (by decide +kernel)

private theorem prime_57531527 : Nat.Prime 57531527 :=
  Repeated53Levels.prime_of_lucas 57531527 5 7 [(2, 1), (13, 1), (1307, 1), (1693, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1307
      · exact prime_1693)
    (by decide +kernel) (by decide +kernel)

private theorem prime_59997151 : Nat.Prime 59997151 :=
  Repeated53Levels.prime_of_lucas 59997151 3 7 [(2, 1), (3, 2), (5, 2), (133327, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_133327)
    (by decide +kernel) (by decide +kernel)

private theorem prime_61112243 : Nat.Prime 61112243 :=
  Repeated53Levels.prime_of_lucas 61112243 2 7 [(2, 1), (23, 1), (73, 1), (18199, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 73)
      · exact prime_18199)
    (by decide +kernel) (by decide +kernel)

private theorem prime_77594507 : Nat.Prime 77594507 :=
  Repeated53Levels.prime_of_lucas 77594507 2 7 [(2, 1), (11, 1), (3527023, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_3527023)
    (by decide +kernel) (by decide +kernel)

private theorem prime_81177259 : Nat.Prime 81177259 :=
  Repeated53Levels.prime_of_lucas 81177259 7 7 [(2, 1), (3, 1), (23, 1), (588241, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_588241)
    (by decide +kernel) (by decide +kernel)

private theorem prime_84462797 : Nat.Prime 84462797 :=
  Repeated53Levels.prime_of_lucas 84462797 2 7 [(2, 2), (11, 1), (61, 1), (31469, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 61)
      · exact prime_31469)
    (by decide +kernel) (by decide +kernel)

private theorem prime_100139009 : Nat.Prime 100139009 :=
  Repeated53Levels.prime_of_lucas 100139009 3 7 [(2, 19), (191, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 191))
    (by decide +kernel) (by decide +kernel)

private theorem prime_103284737 : Nat.Prime 103284737 :=
  Repeated53Levels.prime_of_lucas 103284737 3 7 [(2, 19), (197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 197))
    (by decide +kernel) (by decide +kernel)

private theorem prime_116885539 : Nat.Prime 116885539 :=
  Repeated53Levels.prime_of_lucas 116885539 2 7 [(2, 1), (3, 3), (7, 1), (11, 1), (28111, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_28111)
    (by decide +kernel) (by decide +kernel)

private theorem prime_118509253 : Nat.Prime 118509253 :=
  Repeated53Levels.prime_of_lucas 118509253 2 7 [(2, 2), (3, 1), (157, 1), (62903, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 157)
      · exact prime_62903)
    (by decide +kernel) (by decide +kernel)

private theorem prime_140232263 : Nat.Prime 140232263 :=
  Repeated53Levels.prime_of_lucas 140232263 5 7 [(2, 1), (59, 1), (1188409, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 59)
      · exact prime_1188409)
    (by decide +kernel) (by decide +kernel)

private theorem prime_170466143 : Nat.Prime 170466143 :=
  Repeated53Levels.prime_of_lucas 170466143 5 7 [(2, 1), (7, 1), (11, 1), (1106923, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1106923)
    (by decide +kernel) (by decide +kernel)

private theorem prime_178830979 : Nat.Prime 178830979 :=
  Repeated53Levels.prime_of_lucas 178830979 3 7 [(2, 1), (3, 1), (29805163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_29805163)
    (by decide +kernel) (by decide +kernel)

private theorem prime_195464099 : Nat.Prime 195464099 :=
  Repeated53Levels.prime_of_lucas 195464099 2 7 [(2, 1), (1361, 1), (71809, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1361
      · exact prime_71809)
    (by decide +kernel) (by decide +kernel)

private theorem prime_205522313 : Nat.Prime 205522313 :=
  Repeated53Levels.prime_of_lucas 205522313 3 7 [(2, 3), (31, 1), (857, 1), (967, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 857)
      · exact (by norm_num : Nat.Prime 967))
    (by decide +kernel) (by decide +kernel)

private theorem prime_218628097 : Nat.Prime 218628097 :=
  Repeated53Levels.prime_of_lucas 218628097 5 7 [(2, 19), (3, 1), (139, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 139))
    (by decide +kernel) (by decide +kernel)

private theorem prime_222437603 : Nat.Prime 222437603 :=
  Repeated53Levels.prime_of_lucas 222437603 2 7 [(2, 1), (1259, 1), (88339, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1259
      · exact prime_88339)
    (by decide +kernel) (by decide +kernel)

private theorem prime_228322309 : Nat.Prime 228322309 :=
  Repeated53Levels.prime_of_lucas 228322309 2 7 [(2, 2), (3, 1), (17, 1), (1119227, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_1119227)
    (by decide +kernel) (by decide +kernel)

private theorem prime_234356737 : Nat.Prime 234356737 :=
  Repeated53Levels.prime_of_lucas 234356737 7 7 [(2, 19), (3, 1), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

private theorem prime_290455553 : Nat.Prime 290455553 :=
  Repeated53Levels.prime_of_lucas 290455553 3 8 [(2, 20), (277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem prime_315847999 : Nat.Prime 315847999 :=
  Repeated53Levels.prime_of_lucas 315847999 3 8 [(2, 1), (3, 6), (17, 1), (12743, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_12743)
    (by decide +kernel) (by decide +kernel)

private theorem prime_336068609 : Nat.Prime 336068609 :=
  Repeated53Levels.prime_of_lucas 336068609 3 8 [(2, 19), (641, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 641))
    (by decide +kernel) (by decide +kernel)

private theorem prime_368766221 : Nat.Prime 368766221 :=
  Repeated53Levels.prime_of_lucas 368766221 2 8 [(2, 2), (5, 1), (18438311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_18438311)
    (by decide +kernel) (by decide +kernel)

private theorem prime_399507457 : Nat.Prime 399507457 :=
  Repeated53Levels.prime_of_lucas 399507457 5 8 [(2, 20), (3, 1), (127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 127))
    (by decide +kernel) (by decide +kernel)

private theorem prime_400008289 : Nat.Prime 400008289 :=
  Repeated53Levels.prime_of_lucas 400008289 11 8 [(2, 5), (3, 1), (293, 1), (14221, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 293)
      · exact prime_14221)
    (by decide +kernel) (by decide +kernel)

private theorem prime_404226049 : Nat.Prime 404226049 :=
  Repeated53Levels.prime_of_lucas 404226049 7 8 [(2, 19), (3, 1), (257, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 257))
    (by decide +kernel) (by decide +kernel)

private theorem prime_433586177 : Nat.Prime 433586177 :=
  Repeated53Levels.prime_of_lucas 433586177 3 8 [(2, 19), (827, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 827))
    (by decide +kernel) (by decide +kernel)

private theorem prime_442761217 : Nat.Prime 442761217 :=
  Repeated53Levels.prime_of_lucas 442761217 5 8 [(2, 18), (3, 1), (563, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 563))
    (by decide +kernel) (by decide +kernel)

private theorem prime_464007757 : Nat.Prime 464007757 :=
  Repeated53Levels.prime_of_lucas 464007757 5 8 [(2, 2), (3, 1), (487, 1), (79399, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 487)
      · exact prime_79399)
    (by decide +kernel) (by decide +kernel)

private theorem prime_487063553 : Nat.Prime 487063553 :=
  Repeated53Levels.prime_of_lucas 487063553 3 8 [(2, 19), (929, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 929))
    (by decide +kernel) (by decide +kernel)

private theorem prime_537133057 : Nat.Prime 537133057 :=
  Repeated53Levels.prime_of_lucas 537133057 5 8 [(2, 18), (3, 1), (683, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 683))
    (by decide +kernel) (by decide +kernel)

private theorem prime_553374709 : Nat.Prime 553374709 :=
  Repeated53Levels.prime_of_lucas 553374709 6 8 [(2, 2), (3, 1), (67, 1), (688277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_688277)
    (by decide +kernel) (by decide +kernel)

private theorem prime_619184129 : Nat.Prime 619184129 :=
  Repeated53Levels.prime_of_lucas 619184129 3 8 [(2, 19), (1181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1181)
    (by decide +kernel) (by decide +kernel)

private theorem prime_638058497 : Nat.Prime 638058497 :=
  Repeated53Levels.prime_of_lucas 638058497 3 8 [(2, 19), (1217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1217)
    (by decide +kernel) (by decide +kernel)

private theorem prime_651952129 : Nat.Prime 651952129 :=
  Repeated53Levels.prime_of_lucas 651952129 7 8 [(2, 18), (3, 1), (829, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 829))
    (by decide +kernel) (by decide +kernel)

private theorem prime_702010357 : Nat.Prime 702010357 :=
  Repeated53Levels.prime_of_lucas 702010357 2 8 [(2, 2), (3, 1), (163, 1), (358901, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 163)
      · exact prime_358901)
    (by decide +kernel) (by decide +kernel)

private theorem prime_745537537 : Nat.Prime 745537537 :=
  Repeated53Levels.prime_of_lucas 745537537 5 8 [(2, 20), (3, 2), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_839385089 : Nat.Prime 839385089 :=
  Repeated53Levels.prime_of_lucas 839385089 3 8 [(2, 19), (1601, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1601)
    (by decide +kernel) (by decide +kernel)

private theorem prime_844627969 : Nat.Prime 844627969 :=
  Repeated53Levels.prime_of_lucas 844627969 17 8 [(2, 19), (3, 2), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 179))
    (by decide +kernel) (by decide +kernel)

private theorem prime_862978049 : Nat.Prime 862978049 :=
  Repeated53Levels.prime_of_lucas 862978049 3 8 [(2, 20), (823, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 823))
    (by decide +kernel) (by decide +kernel)

private theorem prime_885522433 : Nat.Prime 885522433 :=
  Repeated53Levels.prime_of_lucas 885522433 5 8 [(2, 19), (3, 1), (563, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 563))
    (by decide +kernel) (by decide +kernel)

private theorem prime_888842923 : Nat.Prime 888842923 :=
  Repeated53Levels.prime_of_lucas 888842923 2 8 [(2, 1), (3, 1), (11, 1), (599, 1), (22483, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 599)
      · exact prime_22483)
    (by decide +kernel) (by decide +kernel)

private theorem prime_894959617 : Nat.Prime 894959617 :=
  Repeated53Levels.prime_of_lucas 894959617 10 8 [(2, 19), (3, 1), (569, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 569))
    (by decide +kernel) (by decide +kernel)

private theorem prime_896008193 : Nat.Prime 896008193 :=
  Repeated53Levels.prime_of_lucas 896008193 3 8 [(2, 19), (1709, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1709)
    (by decide +kernel) (by decide +kernel)

private theorem prime_907018241 : Nat.Prime 907018241 :=
  Repeated53Levels.prime_of_lucas 907018241 3 8 [(2, 20), (5, 1), (173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 173))
    (by decide +kernel) (by decide +kernel)

private theorem prime_997931141 : Nat.Prime 997931141 :=
  Repeated53Levels.prime_of_lucas 997931141 2 8 [(2, 2), (5, 1), (337, 1), (148061, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 337)
      · exact prime_148061)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1074266113 : Nat.Prime 1074266113 :=
  Repeated53Levels.prime_of_lucas 1074266113 5 8 [(2, 19), (3, 1), (683, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 683))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1116209153 : Nat.Prime 1116209153 :=
  Repeated53Levels.prime_of_lucas 1116209153 3 8 [(2, 19), (2129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2129)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1122500609 : Nat.Prime 1122500609 :=
  Repeated53Levels.prime_of_lucas 1122500609 3 8 [(2, 19), (2141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2141)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1153756007 : Nat.Prime 1153756007 :=
  Repeated53Levels.prime_of_lucas 1153756007 5 8 [(2, 1), (13, 1), (44375231, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_44375231)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1163558287 : Nat.Prime 1163558287 :=
  Repeated53Levels.prime_of_lucas 1163558287 3 8 [(2, 1), (3, 2), (11, 1), (61, 1), (96337, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 61)
      · exact prime_96337)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1172832257 : Nat.Prime 1172832257 :=
  Repeated53Levels.prime_of_lucas 1172832257 3 8 [(2, 19), (2237, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2237)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1182742661 : Nat.Prime 1182742661 :=
  Repeated53Levels.prime_of_lucas 1182742661 2 8 [(2, 2), (5, 1), (11, 1), (139, 1), (38677, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 139)
      · exact prime_38677)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1226309633 : Nat.Prime 1226309633 :=
  Repeated53Levels.prime_of_lucas 1226309633 3 8 [(2, 19), (2339, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2339)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1247281153 : Nat.Prime 1247281153 :=
  Repeated53Levels.prime_of_lucas 1247281153 5 8 [(2, 19), (3, 1), (13, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1289224193 : Nat.Prime 1289224193 :=
  Repeated53Levels.prime_of_lucas 1289224193 3 8 [(2, 19), (2459, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2459)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1303904257 : Nat.Prime 1303904257 :=
  Repeated53Levels.prime_of_lucas 1303904257 5 8 [(2, 19), (3, 1), (829, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 829))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1318370947 : Nat.Prime 1318370947 :=
  Repeated53Levels.prime_of_lucas 1318370947 17 8 [(2, 1), (3, 1), (1091, 1), (201401, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1091
      · exact prime_201401)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1336410113 : Nat.Prime 1336410113 :=
  Repeated53Levels.prime_of_lucas 1336410113 3 8 [(2, 19), (2549, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2549)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1395130369 : Nat.Prime 1395130369 :=
  Repeated53Levels.prime_of_lucas 1395130369 7 8 [(2, 19), (3, 1), (887, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 887))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1408761857 : Nat.Prime 1408761857 :=
  Repeated53Levels.prime_of_lucas 1408761857 3 8 [(2, 19), (2687, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2687)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1651681963 : Nat.Prime 1651681963 :=
  Repeated53Levels.prime_of_lucas 1651681963 5 8 [(2, 1), (3, 3), (7, 1), (4369529, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_4369529)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1709178881 : Nat.Prime 1709178881 :=
  Repeated53Levels.prime_of_lucas 1709178881 3 8 [(2, 21), (5, 1), (163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 163))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1729626113 : Nat.Prime 1729626113 :=
  Repeated53Levels.prime_of_lucas 1729626113 3 8 [(2, 19), (3299, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3299)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1767374849 : Nat.Prime 1767374849 :=
  Repeated53Levels.prime_of_lucas 1767374849 3 8 [(2, 19), (3371, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3371)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1814598217 : Nat.Prime 1814598217 :=
  Repeated53Levels.prime_of_lucas 1814598217 7 8 [(2, 3), (3, 2), (89, 1), (199, 1), (1423, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 89)
      · exact (by norm_num : Nat.Prime 199)
      · exact prime_1423)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1849163777 : Nat.Prime 1849163777 :=
  Repeated53Levels.prime_of_lucas 1849163777 3 8 [(2, 19), (3527, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3527)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1856031029 : Nat.Prime 1856031029 :=
  Repeated53Levels.prime_of_lucas 1856031029 2 8 [(2, 2), (464007757, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_464007757)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1863319553 : Nat.Prime 1863319553 :=
  Repeated53Levels.prime_of_lucas 1863319553 3 8 [(2, 20), (1777, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1777)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1890770183 : Nat.Prime 1890770183 :=
  Repeated53Levels.prime_of_lucas 1890770183 5 8 [(2, 1), (7, 1), (419, 1), (322327, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 419)
      · exact prime_322327)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1931476993 : Nat.Prime 1931476993 :=
  Repeated53Levels.prime_of_lucas 1931476993 5 8 [(2, 21), (3, 1), (307, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 307))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1963982849 : Nat.Prime 1963982849 :=
  Repeated53Levels.prime_of_lucas 1963982849 3 8 [(2, 20), (1873, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1873)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2003304449 : Nat.Prime 2003304449 :=
  Repeated53Levels.prime_of_lucas 2003304449 3 8 [(2, 19), (3821, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3821)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2017984513 : Nat.Prime 2017984513 :=
  Repeated53Levels.prime_of_lucas 2017984513 5 8 [(2, 19), (3, 1), (1283, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1283)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2123803307 : Nat.Prime 2123803307 :=
  Repeated53Levels.prime_of_lucas 2123803307 2 8 [(2, 1), (109, 1), (9742217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact prime_9742217)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2338848769 : Nat.Prime 2338848769 :=
  Repeated53Levels.prime_of_lucas 2338848769 7 8 [(2, 19), (3, 1), (1487, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1487)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2349334529 : Nat.Prime 2349334529 :=
  Repeated53Levels.prime_of_lucas 2349334529 3 8 [(2, 19), (4481, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_4481)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2368208897 : Nat.Prime 2368208897 :=
  Repeated53Levels.prime_of_lucas 2368208897 3 8 [(2, 19), (4517, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_4517)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2607808513 : Nat.Prime 2607808513 :=
  Repeated53Levels.prime_of_lucas 2607808513 11 8 [(2, 20), (3, 1), (829, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 829))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2737963009 : Nat.Prime 2737963009 :=
  Repeated53Levels.prime_of_lucas 2737963009 17 8 [(2, 17), (3, 2), (11, 1), (211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 211))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2782396417 : Nat.Prime 2782396417 :=
  Repeated53Levels.prime_of_lucas 2782396417 5 8 [(2, 19), (3, 1), (29, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2844786689 : Nat.Prime 2844786689 :=
  Repeated53Levels.prime_of_lucas 2844786689 3 8 [(2, 20), (2713, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2713)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2999451649 : Nat.Prime 2999451649 :=
  Repeated53Levels.prime_of_lucas 2999451649 17 8 [(2, 19), (3, 1), (1907, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1907)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3074578373 : Nat.Prime 3074578373 :=
  Repeated53Levels.prime_of_lucas 3074578373 2 8 [(2, 2), (163, 1), (4715611, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 163)
      · exact prime_4715611)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3081240577 : Nat.Prime 3081240577 :=
  Repeated53Levels.prime_of_lucas 3081240577 10 8 [(2, 19), (3, 2), (653, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 653))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3092926789 : Nat.Prime 3092926789 :=
  Repeated53Levels.prime_of_lucas 3092926789 2 8 [(2, 2), (3, 3), (7, 1), (79, 1), (51787, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 79)
      · exact prime_51787)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3103780279 : Nat.Prime 3103780279 :=
  Repeated53Levels.prime_of_lucas 3103780279 3 8 [(2, 1), (3, 1), (41, 1), (12616993, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_12616993)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3148349441 : Nat.Prime 3148349441 :=
  Repeated53Levels.prime_of_lucas 3148349441 3 8 [(2, 19), (5, 1), (1201, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_1201)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3304062977 : Nat.Prime 3304062977 :=
  Repeated53Levels.prime_of_lucas 3304062977 3 8 [(2, 20), (23, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3584290313 : Nat.Prime 3584290313 :=
  Repeated53Levels.prime_of_lucas 3584290313 3 8 [(2, 3), (47, 1), (9532687, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_9532687)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3719823361 : Nat.Prime 3719823361 :=
  Repeated53Levels.prime_of_lucas 3719823361 13 8 [(2, 19), (3, 1), (5, 1), (11, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4153409537 : Nat.Prime 4153409537 :=
  Repeated53Levels.prime_of_lucas 4153409537 3 8 [(2, 20), (17, 1), (233, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 233))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4231004161 : Nat.Prime 4231004161 :=
  Repeated53Levels.prime_of_lucas 4231004161 7 8 [(2, 20), (3, 1), (5, 1), (269, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 269))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4241489921 : Nat.Prime 4241489921 :=
  Repeated53Levels.prime_of_lucas 4241489921 3 8 [(2, 20), (5, 1), (809, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 809))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4300210177 : Nat.Prime 4300210177 :=
  Repeated53Levels.prime_of_lucas 4300210177 5 9 [(2, 20), (3, 1), (1367, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1367)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4637851649 : Nat.Prime 4637851649 :=
  Repeated53Levels.prime_of_lucas 4637851649 3 9 [(2, 20), (4423, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_4423)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4740926669 : Nat.Prime 4740926669 :=
  Repeated53Levels.prime_of_lucas 4740926669 2 9 [(2, 2), (101, 1), (11734967, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 101)
      · exact prime_11734967)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4804575233 : Nat.Prime 4804575233 :=
  Repeated53Levels.prime_of_lucas 4804575233 3 9 [(2, 21), (29, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4845469697 : Nat.Prime 4845469697 :=
  Repeated53Levels.prime_of_lucas 4845469697 3 9 [(2, 20), (4621, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_4621)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5059903489 : Nat.Prime 5059903489 :=
  Repeated53Levels.prime_of_lucas 5059903489 17 9 [(2, 19), (3, 1), (3217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3217)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5226627073 : Nat.Prime 5226627073 :=
  Repeated53Levels.prime_of_lucas 5226627073 7 9 [(2, 19), (3, 1), (3323, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3323)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5333057537 : Nat.Prime 5333057537 :=
  Repeated53Levels.prime_of_lucas 5333057537 3 9 [(2, 21), (2543, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2543)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5475926017 : Nat.Prime 5475926017 :=
  Repeated53Levels.prime_of_lucas 5475926017 10 9 [(2, 18), (3, 2), (11, 1), (211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 211))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5965873153 : Nat.Prime 5965873153 :=
  Repeated53Levels.prime_of_lucas 5965873153 5 9 [(2, 19), (3, 1), (3793, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3793)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6022496257 : Nat.Prime 6022496257 :=
  Repeated53Levels.prime_of_lucas 6022496257 10 9 [(2, 19), (3, 1), (7, 1), (547, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 547))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6149156747 : Nat.Prime 6149156747 :=
  Repeated53Levels.prime_of_lucas 6149156747 2 9 [(2, 1), (3074578373, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3074578373)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6162481153 : Nat.Prime 6162481153 :=
  Repeated53Levels.prime_of_lucas 6162481153 5 9 [(2, 20), (3, 2), (653, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 653))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6428295169 : Nat.Prime 6428295169 :=
  Repeated53Levels.prime_of_lucas 6428295169 11 9 [(2, 19), (3, 1), (61, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6755450881 : Nat.Prime 6755450881 :=
  Repeated53Levels.prime_of_lucas 6755450881 17 9 [(2, 19), (3, 1), (5, 1), (859, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 859))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6817841153 : Nat.Prime 6817841153 :=
  Repeated53Levels.prime_of_lucas 6817841153 3 9 [(2, 21), (3251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3251)
    (by decide +kernel) (by decide +kernel)

private theorem prime_7239892993 : Nat.Prime 7239892993 :=
  Repeated53Levels.prime_of_lucas 7239892993 5 9 [(2, 19), (3, 1), (4603, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4603)
    (by decide +kernel) (by decide +kernel)

private theorem prime_7570194433 : Nat.Prime 7570194433 :=
  Repeated53Levels.prime_of_lucas 7570194433 10 9 [(2, 19), (3, 1), (4813, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4813)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8167882753 : Nat.Prime 8167882753 :=
  Repeated53Levels.prime_of_lucas 8167882753 5 9 [(2, 19), (3, 3), (577, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 577))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8181514241 : Nat.Prime 8181514241 :=
  Repeated53Levels.prime_of_lucas 8181514241 3 9 [(2, 19), (5, 1), (3121, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_3121)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8317304833 : Nat.Prime 8317304833 :=
  Repeated53Levels.prime_of_lucas 8317304833 5 9 [(2, 22), (3, 1), (661, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 661))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8711569409 : Nat.Prime 8711569409 :=
  Repeated53Levels.prime_of_lucas 8711569409 3 9 [(2, 22), (31, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8848408577 : Nat.Prime 8848408577 :=
  Repeated53Levels.prime_of_lucas 8848408577 3 9 [(2, 19), (7, 1), (2411, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_2411)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8988393473 : Nat.Prime 8988393473 :=
  Repeated53Levels.prime_of_lucas 8988393473 3 9 [(2, 22), (2143, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2143)
    (by decide +kernel) (by decide +kernel)

private theorem prime_9574023169 : Nat.Prime 9574023169 :=
  Repeated53Levels.prime_of_lucas 9574023169 11 9 [(2, 19), (3, 2), (2029, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2029)
    (by decide +kernel) (by decide +kernel)

private theorem prime_9910091777 : Nat.Prime 9910091777 :=
  Repeated53Levels.prime_of_lucas 9910091777 3 9 [(2, 20), (13, 1), (727, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 727))
    (by decide +kernel) (by decide +kernel)

private theorem prime_10399252481 : Nat.Prime 10399252481 :=
  Repeated53Levels.prime_of_lucas 10399252481 3 9 [(2, 19), (5, 1), (3967, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_3967)
    (by decide +kernel) (by decide +kernel)

private theorem prime_10887589303 : Nat.Prime 10887589303 :=
  Repeated53Levels.prime_of_lucas 10887589303 3 9 [(2, 1), (3, 1), (1814598217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1814598217)
    (by decide +kernel) (by decide +kernel)

private theorem prime_10951852033 : Nat.Prime 10951852033 :=
  Repeated53Levels.prime_of_lucas 10951852033 5 9 [(2, 19), (3, 2), (11, 1), (211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 211))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11026825217 : Nat.Prime 11026825217 :=
  Repeated53Levels.prime_of_lucas 11026825217 3 9 [(2, 22), (11, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 239))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11461925719 : Nat.Prime 11461925719 :=
  Repeated53Levels.prime_of_lucas 11461925719 3 9 [(2, 1), (3, 2), (751, 1), (847901, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 751)
      · exact prime_847901)
    (by decide +kernel) (by decide +kernel)

private theorem prime_11975262209 : Nat.Prime 11975262209 :=
  Repeated53Levels.prime_of_lucas 11975262209 3 9 [(2, 19), (7, 1), (13, 1), (251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 251))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12522618881 : Nat.Prime 12522618881 :=
  Repeated53Levels.prime_of_lucas 12522618881 3 9 [(2, 19), (5, 1), (17, 1), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 281))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12668895233 : Nat.Prime 12668895233 :=
  Repeated53Levels.prime_of_lucas 12668895233 3 9 [(2, 21), (7, 1), (863, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 863))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12742819841 : Nat.Prime 12742819841 :=
  Repeated53Levels.prime_of_lucas 12742819841 3 9 [(2, 19), (5, 1), (4861, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_4861)
    (by decide +kernel) (by decide +kernel)

private theorem prime_13966508033 : Nat.Prime 13966508033 :=
  Repeated53Levels.prime_of_lucas 13966508033 3 9 [(2, 19), (17, 1), (1567, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_1567)
    (by decide +kernel) (by decide +kernel)

private theorem prime_15042871297 : Nat.Prime 15042871297 :=
  Repeated53Levels.prime_of_lucas 15042871297 5 9 [(2, 21), (3, 2), (797, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 797))
    (by decide +kernel) (by decide +kernel)

private theorem prime_15102640129 : Nat.Prime 15102640129 :=
  Repeated53Levels.prime_of_lucas 15102640129 7 9 [(2, 20), (3, 1), (4801, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4801)
    (by decide +kernel) (by decide +kernel)

private theorem prime_15128854529 : Nat.Prime 15128854529 :=
  Repeated53Levels.prime_of_lucas 15128854529 3 9 [(2, 22), (3607, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3607)
    (by decide +kernel) (by decide +kernel)

private theorem prime_15379464193 : Nat.Prime 15379464193 :=
  Repeated53Levels.prime_of_lucas 15379464193 5 9 [(2, 20), (3, 1), (4889, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4889)
    (by decide +kernel) (by decide +kernel)

private theorem prime_15388901377 : Nat.Prime 15388901377 :=
  Repeated53Levels.prime_of_lucas 15388901377 5 9 [(2, 22), (3, 1), (1223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1223)
    (by decide +kernel) (by decide +kernel)

private theorem prime_17762353153 : Nat.Prime 17762353153 :=
  Repeated53Levels.prime_of_lucas 17762353153 7 9 [(2, 19), (3, 1), (23, 1), (491, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 491))
    (by decide +kernel) (by decide +kernel)

private theorem prime_18145607681 : Nat.Prime 18145607681 :=
  Repeated53Levels.prime_of_lucas 18145607681 3 9 [(2, 20), (5, 1), (3461, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_3461)
    (by decide +kernel) (by decide +kernel)

private theorem prime_19028508673 : Nat.Prime 19028508673 :=
  Repeated53Levels.prime_of_lucas 19028508673 5 9 [(2, 20), (3, 1), (23, 1), (263, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 263))
    (by decide +kernel) (by decide +kernel)

private theorem prime_20162543617 : Nat.Prime 20162543617 :=
  Repeated53Levels.prime_of_lucas 20162543617 5 9 [(2, 19), (3, 2), (4273, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4273)
    (by decide +kernel) (by decide +kernel)

private theorem prime_20925382657 : Nat.Prime 20925382657 :=
  Repeated53Levels.prime_of_lucas 20925382657 15 9 [(2, 22), (3, 1), (1663, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1663)
    (by decide +kernel) (by decide +kernel)

private theorem prime_21772408597 : Nat.Prime 21772408597 :=
  Repeated53Levels.prime_of_lucas 21772408597 2 9 [(2, 2), (3, 1), (41, 1), (44252863, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_44252863)
    (by decide +kernel) (by decide +kernel)

private theorem prime_22455779329 : Nat.Prime 22455779329 :=
  Repeated53Levels.prime_of_lucas 22455779329 31 9 [(2, 19), (3, 2), (4759, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4759)
    (by decide +kernel) (by decide +kernel)

private theorem prime_22915055617 : Nat.Prime 22915055617 :=
  Repeated53Levels.prime_of_lucas 22915055617 10 9 [(2, 19), (3, 1), (17, 1), (857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 857))
    (by decide +kernel) (by decide +kernel)

private theorem prime_23917756417 : Nat.Prime 23917756417 :=
  Repeated53Levels.prime_of_lucas 23917756417 10 9 [(2, 18), (3, 1), (17, 1), (1789, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_1789)
    (by decide +kernel) (by decide +kernel)

private theorem prime_24115150849 : Nat.Prime 24115150849 :=
  Repeated53Levels.prime_of_lucas 24115150849 7 9 [(2, 21), (3, 1), (3833, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3833)
    (by decide +kernel) (by decide +kernel)

private theorem prime_24830242231 : Nat.Prime 24830242231 :=
  Repeated53Levels.prime_of_lucas 24830242231 6 9 [(2, 1), (3, 1), (5, 1), (1307, 1), (633263, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_1307
      · exact prime_633263)
    (by decide +kernel) (by decide +kernel)

private theorem prime_25035276289 : Nat.Prime 25035276289 :=
  Repeated53Levels.prime_of_lucas 25035276289 31 9 [(2, 19), (3, 1), (11, 1), (1447, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1447)
    (by decide +kernel) (by decide +kernel)

private theorem prime_25625100289 : Nat.Prime 25625100289 :=
  Repeated53Levels.prime_of_lucas 25625100289 7 9 [(2, 21), (3, 1), (4073, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4073)
    (by decide +kernel) (by decide +kernel)

private theorem prime_25638731777 : Nat.Prime 25638731777 :=
  Repeated53Levels.prime_of_lucas 25638731777 3 9 [(2, 20), (7, 2), (499, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 499))
    (by decide +kernel) (by decide +kernel)

private theorem prime_26400522241 : Nat.Prime 26400522241 :=
  Repeated53Levels.prime_of_lucas 26400522241 29 9 [(2, 19), (3, 3), (5, 1), (373, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 373))
    (by decide +kernel) (by decide +kernel)

private theorem prime_26973044737 : Nat.Prime 26973044737 :=
  Repeated53Levels.prime_of_lucas 26973044737 10 9 [(2, 19), (3, 1), (11, 1), (1559, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1559)
    (by decide +kernel) (by decide +kernel)

private theorem prime_26981957633 : Nat.Prime 26981957633 :=
  Repeated53Levels.prime_of_lucas 26981957633 3 9 [(2, 22), (7, 1), (919, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 919))
    (by decide +kernel) (by decide +kernel)

private theorem prime_28694806529 : Nat.Prime 28694806529 :=
  Repeated53Levels.prime_of_lucas 28694806529 3 9 [(2, 19), (229, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 229)
      · exact (by norm_num : Nat.Prime 239))
    (by decide +kernel) (by decide +kernel)

private theorem prime_28981067777 : Nat.Prime 28981067777 :=
  Repeated53Levels.prime_of_lucas 28981067777 3 9 [(2, 19), (167, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 167)
      · exact (by norm_num : Nat.Prime 331))
    (by decide +kernel) (by decide +kernel)

private theorem prime_29305077761 : Nat.Prime 29305077761 :=
  Repeated53Levels.prime_of_lucas 29305077761 12 9 [(2, 19), (5, 1), (7, 1), (1597, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_1597)
    (by decide +kernel) (by decide +kernel)

private theorem prime_30658265089 : Nat.Prime 30658265089 :=
  Repeated53Levels.prime_of_lucas 30658265089 19 9 [(2, 21), (3, 1), (11, 1), (443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 443))
    (by decide +kernel) (by decide +kernel)

private theorem prime_31824805889 : Nat.Prime 31824805889 :=
  Repeated53Levels.prime_of_lucas 31824805889 3 9 [(2, 19), (101, 1), (601, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 101)
      · exact (by norm_num : Nat.Prime 601))
    (by decide +kernel) (by decide +kernel)

private theorem prime_33179880653 : Nat.Prime 33179880653 :=
  Repeated53Levels.prime_of_lucas 33179880653 2 9 [(2, 2), (19, 1), (53, 1), (8237309, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 53)
      · exact prime_8237309)
    (by decide +kernel) (by decide +kernel)

private theorem prime_34574696449 : Nat.Prime 34574696449 :=
  Repeated53Levels.prime_of_lucas 34574696449 7 9 [(2, 20), (3, 1), (29, 1), (379, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 379))
    (by decide +kernel) (by decide +kernel)

private theorem prime_34719399937 : Nat.Prime 34719399937 :=
  Repeated53Levels.prime_of_lucas 34719399937 5 9 [(2, 20), (3, 2), (13, 1), (283, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 283))
    (by decide +kernel) (by decide +kernel)

private theorem prime_36000746011 : Nat.Prime 36000746011 :=
  Repeated53Levels.prime_of_lucas 36000746011 12 9 [(2, 1), (3, 2), (5, 1), (400008289, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_400008289)
    (by decide +kernel) (by decide +kernel)

private theorem prime_37115121469 : Nat.Prime 37115121469 :=
  Repeated53Levels.prime_of_lucas 37115121469 6 9 [(2, 2), (3, 1), (3092926789, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3092926789)
    (by decide +kernel) (by decide +kernel)

private theorem prime_37641781249 : Nat.Prime 37641781249 :=
  Repeated53Levels.prime_of_lucas 37641781249 13 9 [(2, 21), (3, 1), (31, 1), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 193))
    (by decide +kernel) (by decide +kernel)

private theorem prime_38086901761 : Nat.Prime 38086901761 :=
  Repeated53Levels.prime_of_lucas 38086901761 7 9 [(2, 19), (3, 1), (5, 1), (29, 1), (167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 167))
    (by decide +kernel) (by decide +kernel)

private theorem prime_41007710209 : Nat.Prime 41007710209 :=
  Repeated53Levels.prime_of_lucas 41007710209 13 9 [(2, 22), (3, 1), (3259, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3259)
    (by decide +kernel) (by decide +kernel)

private theorem prime_44017647617 : Nat.Prime 44017647617 :=
  Repeated53Levels.prime_of_lucas 44017647617 3 9 [(2, 19), (59, 1), (1423, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 59)
      · exact prime_1423)
    (by decide +kernel) (by decide +kernel)

private theorem prime_44055920641 : Nat.Prime 44055920641 :=
  Repeated53Levels.prime_of_lucas 44055920641 13 9 [(2, 20), (3, 1), (5, 1), (2801, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_2801)
    (by decide +kernel) (by decide +kernel)

private theorem prime_46590853121 : Nat.Prime 46590853121 :=
  Repeated53Levels.prime_of_lucas 46590853121 11 9 [(2, 19), (5, 1), (7, 1), (2539, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_2539)
    (by decide +kernel) (by decide +kernel)

private theorem prime_47409266689 : Nat.Prime 47409266689 :=
  Repeated53Levels.prime_of_lucas 47409266689 23 9 [(2, 20), (3, 1), (7, 1), (2153, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_2153)
    (by decide +kernel) (by decide +kernel)

private theorem prime_47835512833 : Nat.Prime 47835512833 :=
  Repeated53Levels.prime_of_lucas 47835512833 5 9 [(2, 19), (3, 1), (17, 1), (1789, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_1789)
    (by decide +kernel) (by decide +kernel)

private theorem prime_48062791681 : Nat.Prime 48062791681 :=
  Repeated53Levels.prime_of_lucas 48062791681 23 9 [(2, 18), (3, 1), (5, 1), (17, 1), (719, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 719))
    (by decide +kernel) (by decide +kernel)

private theorem prime_51408535553 : Nat.Prime 51408535553 :=
  Repeated53Levels.prime_of_lucas 51408535553 3 9 [(2, 20), (11, 1), (4457, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_4457)
    (by decide +kernel) (by decide +kernel)

private theorem prime_51542228993 : Nat.Prime 51542228993 :=
  Repeated53Levels.prime_of_lucas 51542228993 3 9 [(2, 19), (37, 1), (2657, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 37)
      · exact prime_2657)
    (by decide +kernel) (by decide +kernel)

private theorem prime_53461123073 : Nat.Prime 53461123073 :=
  Repeated53Levels.prime_of_lucas 53461123073 3 9 [(2, 19), (7, 2), (2081, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_2081)
    (by decide +kernel) (by decide +kernel)

private theorem prime_54208233473 : Nat.Prime 54208233473 :=
  Repeated53Levels.prime_of_lucas 54208233473 3 9 [(2, 20), (17, 1), (3041, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_3041)
    (by decide +kernel) (by decide +kernel)

private theorem prime_54348218369 : Nat.Prime 54348218369 :=
  Repeated53Levels.prime_of_lucas 54348218369 3 9 [(2, 19), (23, 1), (4507, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_4507)
    (by decide +kernel) (by decide +kernel)

private theorem prime_55824089089 : Nat.Prime 55824089089 :=
  Repeated53Levels.prime_of_lucas 55824089089 7 9 [(2, 21), (3, 1), (19, 1), (467, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 467))
    (by decide +kernel) (by decide +kernel)

private theorem prime_57317785601 : Nat.Prime 57317785601 :=
  Repeated53Levels.prime_of_lucas 57317785601 3 9 [(2, 19), (5, 2), (4373, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_4373)
    (by decide +kernel) (by decide +kernel)

private theorem prime_61230022657 : Nat.Prime 61230022657 :=
  Repeated53Levels.prime_of_lucas 61230022657 5 9 [(2, 19), (3, 1), (11, 1), (3539, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_3539)
    (by decide +kernel) (by decide +kernel)

private theorem prime_61703454721 : Nat.Prime 61703454721 :=
  Repeated53Levels.prime_of_lucas 61703454721 17 9 [(2, 20), (3, 1), (5, 1), (3923, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_3923)
    (by decide +kernel) (by decide +kernel)

private theorem prime_65798668289 : Nat.Prime 65798668289 :=
  Repeated53Levels.prime_of_lucas 65798668289 3 9 [(2, 19), (41, 1), (3061, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_3061)
    (by decide +kernel) (by decide +kernel)

private theorem prime_66250080257 : Nat.Prime 66250080257 :=
  Repeated53Levels.prime_of_lucas 66250080257 3 9 [(2, 20), (23, 1), (41, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_66885517313 : Nat.Prime 66885517313 :=
  Repeated53Levels.prime_of_lucas 66885517313 3 9 [(2, 20), (227, 1), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 227)
      · exact (by norm_num : Nat.Prime 281))
    (by decide +kernel) (by decide +kernel)

private theorem prime_66988277761 : Nat.Prime 66988277761 :=
  Repeated53Levels.prime_of_lucas 66988277761 13 9 [(2, 20), (3, 1), (5, 1), (4259, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_4259)
    (by decide +kernel) (by decide +kernel)

private theorem prime_67408232449 : Nat.Prime 67408232449 :=
  Repeated53Levels.prime_of_lucas 67408232449 11 9 [(2, 19), (3, 1), (17, 1), (2521, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_2521)
    (by decide +kernel) (by decide +kernel)

private theorem prime_67989667841 : Nat.Prime 67989667841 :=
  Repeated53Levels.prime_of_lucas 67989667841 3 9 [(2, 23), (5, 1), (1621, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_1621)
    (by decide +kernel) (by decide +kernel)

private theorem prime_68701126657 : Nat.Prime 68701126657 :=
  Repeated53Levels.prime_of_lucas 68701126657 5 9 [(2, 19), (3, 1), (31, 1), (1409, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_1409)
    (by decide +kernel) (by decide +kernel)

private theorem prime_70152355841 : Nat.Prime 70152355841 :=
  Repeated53Levels.prime_of_lucas 70152355841 3 10 [(2, 19), (5, 1), (7, 1), (3823, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_3823)
    (by decide +kernel) (by decide +kernel)

private theorem prime_73908431767 : Nat.Prime 73908431767 :=
  Repeated53Levels.prime_of_lucas 73908431767 3 10 [(2, 1), (3, 2), (13, 1), (315847999, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_315847999)
    (by decide +kernel) (by decide +kernel)

private theorem prime_75384225793 : Nat.Prime 75384225793 :=
  Repeated53Levels.prime_of_lucas 75384225793 5 10 [(2, 22), (3, 2), (1997, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1997)
    (by decide +kernel) (by decide +kernel)

private theorem prime_76043255809 : Nat.Prime 76043255809 :=
  Repeated53Levels.prime_of_lucas 76043255809 14 10 [(2, 19), (3, 1), (13, 1), (3719, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_3719)
    (by decide +kernel) (by decide +kernel)

private theorem prime_79157526529 : Nat.Prime 79157526529 :=
  Repeated53Levels.prime_of_lucas 79157526529 31 10 [(2, 19), (3, 1), (59, 1), (853, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 853))
    (by decide +kernel) (by decide +kernel)

private theorem prime_79341027329 : Nat.Prime 79341027329 :=
  Repeated53Levels.prime_of_lucas 79341027329 3 10 [(2, 19), (41, 1), (3691, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_3691)
    (by decide +kernel) (by decide +kernel)

private theorem prime_79558082561 : Nat.Prime 79558082561 :=
  Repeated53Levels.prime_of_lucas 79558082561 3 10 [(2, 19), (5, 1), (11, 1), (31, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 89))
    (by decide +kernel) (by decide +kernel)

private theorem prime_81188093953 : Nat.Prime 81188093953 :=
  Repeated53Levels.prime_of_lucas 81188093953 5 10 [(2, 20), (3, 2), (7, 1), (1229, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_1229)
    (by decide +kernel) (by decide +kernel)

private theorem prime_82058936321 : Nat.Prime 82058936321 :=
  Repeated53Levels.prime_of_lucas 82058936321 3 10 [(2, 19), (5, 1), (23, 1), (1361, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_1361)
    (by decide +kernel) (by decide +kernel)

private theorem prime_82687347917 : Nat.Prime 82687347917 :=
  Repeated53Levels.prime_of_lucas 82687347917 2 10 [(2, 2), (433, 1), (47740963, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 433)
      · exact prime_47740963)
    (by decide +kernel) (by decide +kernel)

private theorem prime_86750055629 : Nat.Prime 86750055629 :=
  Repeated53Levels.prime_of_lucas 86750055629 2 10 [(2, 2), (587, 1), (36946361, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 587)
      · exact prime_36946361)
    (by decide +kernel) (by decide +kernel)

private theorem prime_87045439489 : Nat.Prime 87045439489 :=
  Repeated53Levels.prime_of_lucas 87045439489 11 10 [(2, 20), (3, 1), (7, 1), (59, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_87737499649 : Nat.Prime 87737499649 :=
  Repeated53Levels.prime_of_lucas 87737499649 19 10 [(2, 20), (3, 4), (1033, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1033)
    (by decide +kernel) (by decide +kernel)

private theorem prime_88455905281 : Nat.Prime 88455905281 :=
  Repeated53Levels.prime_of_lucas 88455905281 19 10 [(2, 17), (3, 3), (5, 1), (4999, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_4999)
    (by decide +kernel) (by decide +kernel)

private theorem prime_89345478461 : Nat.Prime 89345478461 :=
  Repeated53Levels.prime_of_lucas 89345478461 2 10 [(2, 2), (5, 1), (7, 1), (17, 1), (23, 1), (1632179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_1632179)
    (by decide +kernel) (by decide +kernel)

private theorem prime_93612146689 : Nat.Prime 93612146689 :=
  Repeated53Levels.prime_of_lucas 93612146689 14 10 [(2, 19), (3, 3), (17, 1), (389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 389))
    (by decide +kernel) (by decide +kernel)

private theorem prime_93944020993 : Nat.Prime 93944020993 :=
  Repeated53Levels.prime_of_lucas 93944020993 15 10 [(2, 23), (3, 1), (3733, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3733)
    (by decide +kernel) (by decide +kernel)

private theorem prime_95410367147 : Nat.Prime 95410367147 :=
  Repeated53Levels.prime_of_lucas 95410367147 2 10 [(2, 1), (17, 1), (5333, 1), (526193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_5333
      · exact prime_526193)
    (by decide +kernel) (by decide +kernel)

private theorem prime_95483854849 : Nat.Prime 95483854849 :=
  Repeated53Levels.prime_of_lucas 95483854849 14 10 [(2, 19), (3, 1), (17, 1), (3571, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_3571)
    (by decide +kernel) (by decide +kernel)

private theorem prime_96125583361 : Nat.Prime 96125583361 :=
  Repeated53Levels.prime_of_lucas 96125583361 7 10 [(2, 19), (3, 1), (5, 1), (17, 1), (719, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 719))
    (by decide +kernel) (by decide +kernel)

private theorem prime_101141446657 : Nat.Prime 101141446657 :=
  Repeated53Levels.prime_of_lucas 101141446657 5 10 [(2, 23), (3, 1), (4019, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4019)
    (by decide +kernel) (by decide +kernel)

private theorem prime_102927695873 : Nat.Prime 102927695873 :=
  Repeated53Levels.prime_of_lucas 102927695873 3 10 [(2, 19), (47, 1), (4177, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_4177)
    (by decide +kernel) (by decide +kernel)

private theorem prime_111101607937 : Nat.Prime 111101607937 :=
  Repeated53Levels.prime_of_lucas 111101607937 5 10 [(2, 18), (3, 3), (11, 1), (1427, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1427)
    (by decide +kernel) (by decide +kernel)

private theorem prime_113379901441 : Nat.Prime 113379901441 :=
  Repeated53Levels.prime_of_lucas 113379901441 19 10 [(2, 19), (3, 1), (5, 1), (13, 1), (1109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1109)
    (by decide +kernel) (by decide +kernel)

private theorem prime_127165530113 : Nat.Prime 127165530113 :=
  Repeated53Levels.prime_of_lucas 127165530113 3 10 [(2, 19), (59, 1), (4111, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 59)
      · exact prime_4111)
    (by decide +kernel) (by decide +kernel)

private theorem prime_127222153217 : Nat.Prime 127222153217 :=
  Repeated53Levels.prime_of_lucas 127222153217 3 10 [(2, 19), (151, 1), (1607, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 151)
      · exact prime_1607)
    (by decide +kernel) (by decide +kernel)

private theorem prime_130086862849 : Nat.Prime 130086862849 :=
  Repeated53Levels.prime_of_lucas 130086862849 13 10 [(2, 19), (3, 2), (19, 1), (1451, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_1451)
    (by decide +kernel) (by decide +kernel)

private theorem prime_130573926401 : Nat.Prime 130573926401 :=
  Repeated53Levels.prime_of_lucas 130573926401 3 10 [(2, 20), (5, 2), (17, 1), (293, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 293))
    (by decide +kernel) (by decide +kernel)

private theorem prime_140275351553 : Nat.Prime 140275351553 :=
  Repeated53Levels.prime_of_lucas 140275351553 3 10 [(2, 20), (7, 1), (29, 1), (659, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 659))
    (by decide +kernel) (by decide +kernel)

private theorem prime_142777778177 : Nat.Prime 142777778177 :=
  Repeated53Levels.prime_of_lucas 142777778177 3 10 [(2, 19), (11, 1), (19, 1), (1303, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_1303)
    (by decide +kernel) (by decide +kernel)

private theorem prime_144179724289 : Nat.Prime 144179724289 :=
  Repeated53Levels.prime_of_lucas 144179724289 11 10 [(2, 19), (3, 1), (31, 1), (2957, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_2957)
    (by decide +kernel) (by decide +kernel)

private theorem prime_147188088833 : Nat.Prime 147188088833 :=
  Repeated53Levels.prime_of_lucas 147188088833 3 10 [(2, 19), (383, 1), (733, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 383)
      · exact (by norm_num : Nat.Prime 733))
    (by decide +kernel) (by decide +kernel)

private theorem prime_152426250241 : Nat.Prime 152426250241 :=
  Repeated53Levels.prime_of_lucas 152426250241 28 10 [(2, 20), (3, 1), (5, 1), (11, 1), (881, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 881))
    (by decide +kernel) (by decide +kernel)

private theorem prime_153200099329 : Nat.Prime 153200099329 :=
  Repeated53Levels.prime_of_lucas 153200099329 11 10 [(2, 20), (3, 1), (31, 1), (1571, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_1571)
    (by decide +kernel) (by decide +kernel)

private theorem prime_153681395713 : Nat.Prime 153681395713 :=
  Repeated53Levels.prime_of_lucas 153681395713 10 10 [(2, 21), (3, 1), (13, 1), (1879, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1879)
    (by decide +kernel) (by decide +kernel)

private theorem prime_160988397569 : Nat.Prime 160988397569 :=
  Repeated53Levels.prime_of_lucas 160988397569 3 10 [(2, 19), (67, 1), (4583, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_4583)
    (by decide +kernel) (by decide +kernel)

private theorem prime_175506456577 : Nat.Prime 175506456577 :=
  Repeated53Levels.prime_of_lucas 175506456577 15 10 [(2, 24), (3, 1), (11, 1), (317, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 317))
    (by decide +kernel) (by decide +kernel)

private theorem prime_176911810561 : Nat.Prime 176911810561 :=
  Repeated53Levels.prime_of_lucas 176911810561 7 10 [(2, 18), (3, 3), (5, 1), (4999, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_4999)
    (by decide +kernel) (by decide +kernel)

private theorem prime_182142369793 : Nat.Prime 182142369793 :=
  Repeated53Levels.prime_of_lucas 182142369793 5 10 [(2, 19), (3, 4), (4289, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_4289)
    (by decide +kernel) (by decide +kernel)

private theorem prime_185921437697 : Nat.Prime 185921437697 :=
  Repeated53Levels.prime_of_lucas 185921437697 3 10 [(2, 19), (131, 1), (2707, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 131)
      · exact prime_2707)
    (by decide +kernel) (by decide +kernel)

private theorem prime_188194226177 : Nat.Prime 188194226177 :=
  Repeated53Levels.prime_of_lucas 188194226177 3 10 [(2, 22), (11, 1), (4079, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_4079)
    (by decide +kernel) (by decide +kernel)

private theorem prime_199672987649 : Nat.Prime 199672987649 :=
  Repeated53Levels.prime_of_lucas 199672987649 3 10 [(2, 20), (109, 1), (1747, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact prime_1747)
    (by decide +kernel) (by decide +kernel)

private theorem prime_200753545217 : Nat.Prime 200753545217 :=
  Repeated53Levels.prime_of_lucas 200753545217 3 10 [(2, 19), (7, 1), (19, 1), (2879, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_2879)
    (by decide +kernel) (by decide +kernel)

private theorem prime_203520737281 : Nat.Prime 203520737281 :=
  Repeated53Levels.prime_of_lucas 203520737281 19 10 [(2, 19), (3, 1), (5, 1), (7, 1), (3697, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_3697)
    (by decide +kernel) (by decide +kernel)

private theorem prime_211131826177 : Nat.Prime 211131826177 :=
  Repeated53Levels.prime_of_lucas 211131826177 10 10 [(2, 20), (3, 1), (41, 1), (1637, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_1637)
    (by decide +kernel) (by decide +kernel)

private theorem prime_212210810881 : Nat.Prime 212210810881 :=
  Repeated53Levels.prime_of_lucas 212210810881 17 10 [(2, 22), (3, 1), (5, 1), (3373, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_3373)
    (by decide +kernel) (by decide +kernel)

private theorem prime_222203215873 : Nat.Prime 222203215873 :=
  Repeated53Levels.prime_of_lucas 222203215873 5 10 [(2, 19), (3, 3), (11, 1), (1427, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1427)
    (by decide +kernel) (by decide +kernel)

private theorem prime_227242147841 : Nat.Prime 227242147841 :=
  Repeated53Levels.prime_of_lucas 227242147841 3 10 [(2, 20), (5, 1), (89, 1), (487, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 89)
      · exact (by norm_num : Nat.Prime 487))
    (by decide +kernel) (by decide +kernel)

private theorem prime_248772034561 : Nat.Prime 248772034561 :=
  Repeated53Levels.prime_of_lucas 248772034561 11 10 [(2, 19), (3, 1), (5, 1), (7, 1), (4519, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_4519)
    (by decide +kernel) (by decide +kernel)

private theorem prime_254273912833 : Nat.Prime 254273912833 :=
  Repeated53Levels.prime_of_lucas 254273912833 5 10 [(2, 19), (3, 1), (41, 1), (3943, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_3943)
    (by decide +kernel) (by decide +kernel)

private theorem prime_260994236417 : Nat.Prime 260994236417 :=
  Repeated53Levels.prime_of_lucas 260994236417 3 10 [(2, 19), (293, 1), (1699, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 293)
      · exact prime_1699)
    (by decide +kernel) (by decide +kernel)

private theorem prime_279566614529 : Nat.Prime 279566614529 :=
  Repeated53Levels.prime_of_lucas 279566614529 3 10 [(2, 19), (31, 1), (103, 1), (167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 103)
      · exact (by norm_num : Nat.Prime 167))
    (by decide +kernel) (by decide +kernel)

private theorem prime_331798806529 : Nat.Prime 331798806529 :=
  Repeated53Levels.prime_of_lucas 331798806529 13 10 [(2, 22), (3, 1), (7, 1), (3767, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_3767)
    (by decide +kernel) (by decide +kernel)

private theorem prime_332123865089 : Nat.Prime 332123865089 :=
  Repeated53Levels.prime_of_lucas 332123865089 3 10 [(2, 21), (29, 1), (43, 1), (127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 127))
    (by decide +kernel) (by decide +kernel)

private theorem prime_347623391233 : Nat.Prime 347623391233 :=
  Repeated53Levels.prime_of_lucas 347623391233 7 10 [(2, 19), (3, 3), (13, 1), (1889, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1889)
    (by decide +kernel) (by decide +kernel)

private theorem prime_353823621121 : Nat.Prime 353823621121 :=
  Repeated53Levels.prime_of_lucas 353823621121 14 10 [(2, 19), (3, 3), (5, 1), (4999, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_4999)
    (by decide +kernel) (by decide +kernel)

private theorem prime_376180310017 : Nat.Prime 376180310017 :=
  Repeated53Levels.prime_of_lucas 376180310017 10 10 [(2, 19), (3, 2), (7, 2), (1627, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_1627)
    (by decide +kernel) (by decide +kernel)

private theorem prime_376244797441 : Nat.Prime 376244797441 :=
  Repeated53Levels.prime_of_lucas 376244797441 13 10 [(2, 20), (3, 1), (5, 1), (19, 1), (1259, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_1259)
    (by decide +kernel) (by decide +kernel)

private theorem prime_382111580161 : Nat.Prime 382111580161 :=
  Repeated53Levels.prime_of_lucas 382111580161 7 10 [(2, 21), (3, 2), (5, 1), (4049, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_4049)
    (by decide +kernel) (by decide +kernel)

private theorem prime_395557994497 : Nat.Prime 395557994497 :=
  Repeated53Levels.prime_of_lucas 395557994497 5 10 [(2, 19), (3, 1), (7, 1), (37, 1), (971, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 971))
    (by decide +kernel) (by decide +kernel)

private theorem prime_408013504513 : Nat.Prime 408013504513 :=
  Repeated53Levels.prime_of_lucas 408013504513 5 10 [(2, 23), (3, 1), (31, 1), (523, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 523))
    (by decide +kernel) (by decide +kernel)

private theorem prime_408609095681 : Nat.Prime 408609095681 :=
  Repeated53Levels.prime_of_lucas 408609095681 3 10 [(2, 24), (5, 1), (4871, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_4871)
    (by decide +kernel) (by decide +kernel)

private theorem prime_429603684353 : Nat.Prime 429603684353 :=
  Repeated53Levels.prime_of_lucas 429603684353 3 10 [(2, 21), (127, 1), (1613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 127)
      · exact prime_1613)
    (by decide +kernel) (by decide +kernel)

private theorem prime_430440972289 : Nat.Prime 430440972289 :=
  Repeated53Levels.prime_of_lucas 430440972289 7 10 [(2, 19), (3, 1), (211, 1), (1297, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 211)
      · exact prime_1297)
    (by decide +kernel) (by decide +kernel)

private theorem prime_467069304833 : Nat.Prime 467069304833 :=
  Repeated53Levels.prime_of_lucas 467069304833 3 10 [(2, 23), (13, 1), (4283, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_4283)
    (by decide +kernel) (by decide +kernel)

private theorem prime_499913850881 : Nat.Prime 499913850881 :=
  Repeated53Levels.prime_of_lucas 499913850881 3 10 [(2, 20), (5, 1), (97, 1), (983, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 97)
      · exact (by norm_num : Nat.Prime 983))
    (by decide +kernel) (by decide +kernel)

private theorem prime_502965731329 : Nat.Prime 502965731329 :=
  Repeated53Levels.prime_of_lucas 502965731329 11 10 [(2, 19), (3, 1), (89, 1), (3593, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 89)
      · exact prime_3593)
    (by decide +kernel) (by decide +kernel)

private theorem prime_541744168961 : Nat.Prime 541744168961 :=
  Repeated53Levels.prime_of_lucas 541744168961 6 10 [(2, 19), (5, 1), (47, 1), (4397, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_4397)
    (by decide +kernel) (by decide +kernel)

private theorem prime_550230294529 : Nat.Prime 550230294529 :=
  Repeated53Levels.prime_of_lucas 550230294529 19 10 [(2, 19), (3, 2), (29, 1), (4021, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_4021)
    (by decide +kernel) (by decide +kernel)

private theorem prime_572462202881 : Nat.Prime 572462202881 :=
  Repeated53Levels.prime_of_lucas 572462202881 11 10 [(2, 19), (5, 1), (131, 1), (1667, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 131)
      · exact prime_1667)
    (by decide +kernel) (by decide +kernel)

private theorem prime_590149582849 : Nat.Prime 590149582849 :=
  Repeated53Levels.prime_of_lucas 590149582849 11 10 [(2, 19), (3, 2), (7, 1), (17, 1), (1051, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_1051)
    (by decide +kernel) (by decide +kernel)

private theorem prime_600482775041 : Nat.Prime 600482775041 :=
  Repeated53Levels.prime_of_lucas 600482775041 6 10 [(2, 20), (5, 1), (53, 1), (2161, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 53)
      · exact prime_2161)
    (by decide +kernel) (by decide +kernel)

private theorem prime_603933638657 : Nat.Prime 603933638657 :=
  Repeated53Levels.prime_of_lucas 603933638657 3 10 [(2, 22), (109, 1), (1321, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact prime_1321)
    (by decide +kernel) (by decide +kernel)

private theorem prime_630133358593 : Nat.Prime 630133358593 :=
  Repeated53Levels.prime_of_lucas 630133358593 5 10 [(2, 21), (3, 1), (47, 1), (2131, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_2131)
    (by decide +kernel) (by decide +kernel)

private theorem prime_647850098689 : Nat.Prime 647850098689 :=
  Repeated53Levels.prime_of_lucas 647850098689 17 10 [(2, 21), (3, 1), (13, 1), (89, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 89))
    (by decide +kernel) (by decide +kernel)

private theorem prime_670533419009 : Nat.Prime 670533419009 :=
  Repeated53Levels.prime_of_lucas 670533419009 3 10 [(2, 19), (443, 1), (2887, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 443)
      · exact prime_2887)
    (by decide +kernel) (by decide +kernel)

private theorem prime_681595371521 : Nat.Prime 681595371521 :=
  Repeated53Levels.prime_of_lucas 681595371521 3 10 [(2, 22), (5, 1), (7, 1), (4643, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_4643)
    (by decide +kernel) (by decide +kernel)

private theorem prime_692021886977 : Nat.Prime 692021886977 :=
  Repeated53Levels.prime_of_lucas 692021886977 3 10 [(2, 19), (7, 1), (193, 1), (977, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 193)
      · exact (by norm_num : Nat.Prime 977))
    (by decide +kernel) (by decide +kernel)

private theorem prime_728799117313 : Nat.Prime 728799117313 :=
  Repeated53Levels.prime_of_lucas 728799117313 13 10 [(2, 20), (3, 1), (7, 1), (23, 1), (1439, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_1439)
    (by decide +kernel) (by decide +kernel)

private theorem prime_732006187009 : Nat.Prime 732006187009 :=
  Repeated53Levels.prime_of_lucas 732006187009 21 10 [(2, 19), (3, 1), (337, 1), (1381, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 337)
      · exact prime_1381)
    (by decide +kernel) (by decide +kernel)

private theorem prime_738234204161 : Nat.Prime 738234204161 :=
  Repeated53Levels.prime_of_lucas 738234204161 3 10 [(2, 20), (5, 1), (139, 1), (1013, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 139)
      · exact prime_1013)
    (by decide +kernel) (by decide +kernel)

private theorem prime_754150014977 : Nat.Prime 754150014977 :=
  Repeated53Levels.prime_of_lucas 754150014977 3 10 [(2, 19), (419, 1), (3433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 419)
      · exact prime_3433)
    (by decide +kernel) (by decide +kernel)

private theorem prime_826873479169 : Nat.Prime 826873479169 :=
  Repeated53Levels.prime_of_lucas 826873479169 7 10 [(2, 23), (3, 1), (11, 1), (29, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem prime_838135185409 : Nat.Prime 838135185409 :=
  Repeated53Levels.prime_of_lucas 838135185409 19 10 [(2, 22), (3, 4), (2467, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2467)
    (by decide +kernel) (by decide +kernel)

private theorem prime_854051782657 : Nat.Prime 854051782657 :=
  Repeated53Levels.prime_of_lucas 854051782657 5 10 [(2, 18), (3, 1), (19, 1), (61, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem prime_857957990401 : Nat.Prime 857957990401 :=
  Repeated53Levels.prime_of_lucas 857957990401 13 10 [(2, 19), (3, 2), (5, 2), (7, 1), (1039, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_1039)
    (by decide +kernel) (by decide +kernel)

private theorem prime_867500556289 : Nat.Prime 867500556289 :=
  Repeated53Levels.prime_of_lucas 867500556289 7 10 [(2, 20), (3, 1), (97, 1), (2843, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 97)
      · exact prime_2843)
    (by decide +kernel) (by decide +kernel)

private theorem prime_909291552769 : Nat.Prime 909291552769 :=
  Repeated53Levels.prime_of_lucas 909291552769 11 10 [(2, 25), (3, 2), (3011, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3011)
    (by decide +kernel) (by decide +kernel)

private theorem prime_977669718017 : Nat.Prime 977669718017 :=
  Repeated53Levels.prime_of_lucas 977669718017 3 10 [(2, 19), (1249, 1), (1493, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1249
      · exact prime_1493)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1006032125953 : Nat.Prime 1006032125953 :=
  Repeated53Levels.prime_of_lucas 1006032125953 5 10 [(2, 20), (3, 2), (7, 1), (97, 1), (157, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 97)
      · exact (by norm_num : Nat.Prime 157))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1036073828353 : Nat.Prime 1036073828353 :=
  Repeated53Levels.prime_of_lucas 1036073828353 5 10 [(2, 20), (3, 1), (373, 1), (883, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 373)
      · exact (by norm_num : Nat.Prime 883))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1057434370049 : Nat.Prime 1057434370049 :=
  Repeated53Levels.prime_of_lucas 1057434370049 3 10 [(2, 26), (7, 1), (2251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_2251)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1057937686529 : Nat.Prime 1057937686529 :=
  Repeated53Levels.prime_of_lucas 1057937686529 3 10 [(2, 25), (41, 1), (769, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 769))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1149633036289 : Nat.Prime 1149633036289 :=
  Repeated53Levels.prime_of_lucas 1149633036289 7 11 [(2, 19), (3, 4), (11, 1), (23, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1175054712833 : Nat.Prime 1175054712833 :=
  Repeated53Levels.prime_of_lucas 1175054712833 5 11 [(2, 19), (7, 1), (11, 1), (13, 1), (2239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_2239)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1214030282753 : Nat.Prime 1214030282753 :=
  Repeated53Levels.prime_of_lucas 1214030282753 3 11 [(2, 19), (7, 1), (293, 1), (1129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 293)
      · exact prime_1129)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1214139334657 : Nat.Prime 1214139334657 :=
  Repeated53Levels.prime_of_lucas 1214139334657 5 11 [(2, 19), (3, 1), (233, 1), (3313, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 233)
      · exact prime_3313)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1275936636929 : Nat.Prime 1275936636929 :=
  Repeated53Levels.prime_of_lucas 1275936636929 3 11 [(2, 22), (61, 1), (4987, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 61)
      · exact prime_4987)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1284651614209 : Nat.Prime 1284651614209 :=
  Repeated53Levels.prime_of_lucas 1284651614209 11 11 [(2, 18), (3, 1), (61, 2), (439, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 439))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1335258775553 : Nat.Prime 1335258775553 :=
  Repeated53Levels.prime_of_lucas 1335258775553 3 11 [(2, 21), (13, 1), (17, 1), (43, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1368028348417 : Nat.Prime 1368028348417 :=
  Repeated53Levels.prime_of_lucas 1368028348417 5 11 [(2, 19), (3, 3), (241, 1), (401, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 241)
      · exact (by norm_num : Nat.Prime 401))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1438989680641 : Nat.Prime 1438989680641 :=
  Repeated53Levels.prime_of_lucas 1438989680641 22 11 [(2, 19), (3, 1), (5, 1), (67, 1), (2731, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_2731)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1450799792129 : Nat.Prime 1450799792129 :=
  Repeated53Levels.prime_of_lucas 1450799792129 3 11 [(2, 19), (271, 1), (10211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 271)
      · exact prime_10211)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1558835101697 : Nat.Prime 1558835101697 :=
  Repeated53Levels.prime_of_lucas 1558835101697 3 11 [(2, 20), (457, 1), (3253, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 457)
      · exact prime_3253)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1558918987777 : Nat.Prime 1558918987777 :=
  Repeated53Levels.prime_of_lucas 1558918987777 5 11 [(2, 20), (3, 3), (17, 1), (41, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1633919434753 : Nat.Prime 1633919434753 :=
  Repeated53Levels.prime_of_lucas 1633919434753 10 11 [(2, 20), (3, 1), (11, 1), (23, 1), (2053, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_2053)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1653746958337 : Nat.Prime 1653746958337 :=
  Repeated53Levels.prime_of_lucas 1653746958337 7 11 [(2, 24), (3, 1), (11, 1), (29, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1687327604737 : Nat.Prime 1687327604737 :=
  Repeated53Levels.prime_of_lucas 1687327604737 7 11 [(2, 20), (3, 1), (251, 1), (2137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 251)
      · exact prime_2137)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1708103565313 : Nat.Prime 1708103565313 :=
  Repeated53Levels.prime_of_lucas 1708103565313 5 11 [(2, 19), (3, 1), (19, 1), (61, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1734054248449 : Nat.Prime 1734054248449 :=
  Repeated53Levels.prime_of_lucas 1734054248449 22 11 [(2, 20), (3, 3), (23, 1), (2663, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_2663)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1948058124289 : Nat.Prime 1948058124289 :=
  Repeated53Levels.prime_of_lucas 1948058124289 11 11 [(2, 20), (3, 1), (223, 1), (2777, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 223)
      · exact prime_2777)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1990861520897 : Nat.Prime 1990861520897 :=
  Repeated53Levels.prime_of_lucas 1990861520897 3 11 [(2, 19), (1451, 1), (2617, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1451
      · exact prime_2617)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1994995531777 : Nat.Prime 1994995531777 :=
  Repeated53Levels.prime_of_lucas 1994995531777 10 11 [(2, 24), (3, 1), (13, 1), (3049, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_3049)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2002717769729 : Nat.Prime 2002717769729 :=
  Repeated53Levels.prime_of_lucas 2002717769729 3 11 [(2, 19), (13, 1), (61, 1), (4817, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 61)
      · exact prime_4817)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2039760027649 : Nat.Prime 2039760027649 :=
  Repeated53Levels.prime_of_lucas 2039760027649 17 11 [(2, 18), (3, 2), (7, 1), (113, 1), (1093, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 113)
      · exact prime_1093)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2143750717441 : Nat.Prime 2143750717441 :=
  Repeated53Levels.prime_of_lucas 2143750717441 13 11 [(2, 23), (3, 4), (5, 1), (631, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 631))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2236585869313 : Nat.Prime 2236585869313 :=
  Repeated53Levels.prime_of_lucas 2236585869313 7 11 [(2, 19), (3, 1), (449, 1), (3167, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 449)
      · exact prime_3167)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2328126554113 : Nat.Prime 2328126554113 :=
  Repeated53Levels.prime_of_lucas 2328126554113 5 11 [(2, 19), (3, 1), (617, 1), (2399, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 617)
      · exact prime_2399)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2351767748609 : Nat.Prime 2351767748609 :=
  Repeated53Levels.prime_of_lucas 2351767748609 3 11 [(2, 19), (811, 1), (5531, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 811)
      · exact prime_5531)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2361156698113 : Nat.Prime 2361156698113 :=
  Repeated53Levels.prime_of_lucas 2361156698113 7 11 [(2, 19), (3, 1), (1103, 1), (1361, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1103
      · exact prime_1361)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2454444834817 : Nat.Prime 2454444834817 :=
  Repeated53Levels.prime_of_lucas 2454444834817 7 11 [(2, 20), (3, 1), (13, 1), (47, 1), (1277, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_1277)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2457033768961 : Nat.Prime 2457033768961 :=
  Repeated53Levels.prime_of_lucas 2457033768961 17 11 [(2, 21), (3, 1), (5, 1), (37, 1), (2111, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 37)
      · exact prime_2111)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2560071565313 : Nat.Prime 2560071565313 :=
  Repeated53Levels.prime_of_lucas 2560071565313 3 11 [(2, 19), (1193, 1), (4093, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1193
      · exact prime_4093)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2569303228417 : Nat.Prime 2569303228417 :=
  Repeated53Levels.prime_of_lucas 2569303228417 5 11 [(2, 19), (3, 1), (61, 2), (439, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 439))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2617579143169 : Nat.Prime 2617579143169 :=
  Repeated53Levels.prime_of_lucas 2617579143169 17 11 [(2, 21), (3, 1), (11, 1), (109, 1), (347, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 109)
      · exact (by norm_num : Nat.Prime 347))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2656233848833 : Nat.Prime 2656233848833 :=
  Repeated53Levels.prime_of_lucas 2656233848833 5 11 [(2, 21), (3, 1), (103, 1), (4099, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 103)
      · exact prime_4099)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2940794306561 : Nat.Prime 2940794306561 :=
  Repeated53Levels.prime_of_lucas 2940794306561 3 11 [(2, 24), (5, 1), (11, 1), (3187, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_3187)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2954088677377 : Nat.Prime 2954088677377 :=
  Repeated53Levels.prime_of_lucas 2954088677377 5 11 [(2, 19), (3, 2), (479, 1), (1307, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 479)
      · exact prime_1307)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2968000135169 : Nat.Prime 2968000135169 :=
  Repeated53Levels.prime_of_lucas 2968000135169 3 11 [(2, 19), (2129, 1), (2659, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_2129
      · exact prime_2659)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2999171153921 : Nat.Prime 2999171153921 :=
  Repeated53Levels.prime_of_lucas 2999171153921 3 11 [(2, 19), (5, 1), (239, 1), (4787, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 239)
      · exact prime_4787)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3208223653889 : Nat.Prime 3208223653889 :=
  Repeated53Levels.prime_of_lucas 3208223653889 12 11 [(2, 19), (11, 1), (17, 1), (43, 1), (761, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 761))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3413906030593 : Nat.Prime 3413906030593 :=
  Repeated53Levels.prime_of_lucas 3413906030593 10 11 [(2, 19), (3, 4), (19, 1), (4231, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_4231)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3438901460993 : Nat.Prime 3438901460993 :=
  Repeated53Levels.prime_of_lucas 3438901460993 3 11 [(2, 23), (109, 1), (3761, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact prime_3761)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3635302367233 : Nat.Prime 3635302367233 :=
  Repeated53Levels.prime_of_lucas 3635302367233 5 11 [(2, 19), (3, 3), (71, 1), (3617, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 71)
      · exact prime_3617)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3752510095361 : Nat.Prime 3752510095361 :=
  Repeated53Levels.prime_of_lucas 3752510095361 3 11 [(2, 19), (5, 1), (13, 1), (29, 1), (3797, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_3797)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4079520055297 : Nat.Prime 4079520055297 :=
  Repeated53Levels.prime_of_lucas 4079520055297 5 11 [(2, 19), (3, 2), (7, 1), (113, 1), (1093, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 113)
      · exact prime_1093)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4190279565313 : Nat.Prime 4190279565313 :=
  Repeated53Levels.prime_of_lucas 4190279565313 10 11 [(2, 21), (3, 3), (43, 1), (1721, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact prime_1721)
    (by decide +kernel) (by decide +kernel)

private theorem prime_6512411462861 : Nat.Prime 6512411462861 :=
  Repeated53Levels.prime_of_lucas 6512411462861 2 11 [(2, 2), (5, 1), (883, 1), (368766221, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 883)
      · exact prime_368766221)
    (by decide +kernel) (by decide +kernel)

private theorem prime_7464222720001 : Nat.Prime 7464222720001 :=
  Repeated53Levels.prime_of_lucas 7464222720001 7 11 [(2, 19), (3, 2), (5, 4), (2531, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_2531)
    (by decide +kernel) (by decide +kernel)

private theorem prime_65124114628609 : Nat.Prime 65124114628609 :=
  Repeated53Levels.prime_of_lucas 65124114628609 38 12 [(2, 19), (3, 4), (7, 1), (73, 1), (3001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact prime_3001)
    (by decide +kernel) (by decide +kernel)

private theorem prime_72984420155393 : Nat.Prime 72984420155393 :=
  Repeated53Levels.prime_of_lucas 72984420155393 3 12 [(2, 20), (109, 1), (113, 1), (5651, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact (by norm_num : Nat.Prime 113)
      · exact prime_5651)
    (by decide +kernel) (by decide +kernel)

private theorem prime_130248229257217 : Nat.Prime 130248229257217 :=
  Repeated53Levels.prime_of_lucas 130248229257217 10 12 [(2, 20), (3, 4), (7, 1), (73, 1), (3001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact prime_3001)
    (by decide +kernel) (by decide +kernel)

private theorem prime_157129325936641 : Nat.Prime 157129325936641 :=
  Repeated53Levels.prime_of_lucas 157129325936641 26 12 [(2, 19), (3, 5), (5, 1), (31, 1), (73, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1033412632117249 : Nat.Prime 1033412632117249 :=
  Repeated53Levels.prime_of_lucas 1033412632117249 7 13 [(2, 19), (3, 1), (37, 1), (191, 1), (239, 1), (389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 191)
      · exact (by norm_num : Nat.Prime 239)
      · exact (by norm_num : Nat.Prime 389))
    (by decide +kernel) (by decide +kernel)

/-- All 263 forbidden divisors of the odd cofactor. -/
def forbidden : List ℕ :=
  [9, 19, 37, 73, 107, 109, 113, 129, 137, 139, 163, 173, 183, 191, 193, 197, 227, 229, 233, 237, 239, 251, 257, 267, 271, 277, 281, 293, 331, 373, 381, 389, 401, 447, 457, 467, 471, 487, 491, 499, 523, 537, 569, 577, 601, 633, 641, 659, 661, 683, 727, 733, 761, 769, 789, 797, 807, 809, 811, 823, 827, 849, 853, 859, 863, 919, 921, 929, 951, 977, 983, 1013, 1033, 1041, 1103, 1129, 1137, 1181, 1193, 1201, 1217, 1229, 1283, 1303, 1307, 1321, 1329, 1361, 1367, 1423, 1427, 1439, 1451, 1487, 1493, 1559, 1567, 1597, 1601, 1607, 1613, 1621, 1627, 1637, 1641, 1663, 1667, 1689, 1699, 1709, 1721, 1747, 1769, 1777, 1789, 1851, 1873, 1879, 1889, 1893, 1907, 1959, 1997, 2029, 2053, 2077, 2081, 2111, 2129, 2131, 2137, 2141, 2143, 2153, 2157, 2161, 2237, 2239, 2251, 2291, 2339, 2411, 2459, 2467, 2487, 2521, 2539, 2543, 2549, 2571, 2617, 2643, 2649, 2657, 2659, 2661, 2663, 2687, 2707, 2713, 2731, 2747, 2759, 2777, 2801, 2843, 2879, 2881, 2887, 2913, 2957, 2987, 3011, 3041, 3049, 3061, 3117, 3121, 3153, 3167, 3187, 3193, 3217, 3239, 3251, 3259, 3279, 3299, 3313, 3323, 3327, 3371, 3373, 3433, 3461, 3527, 3539, 3571, 3593, 3607, 3617, 3669, 3683, 3691, 3697, 3719, 3721, 3733, 3761, 3767, 3777, 3793, 3797, 3821, 3823, 3831, 3833, 3891, 3923, 3943, 3953, 3967, 4019, 4021, 4049, 4073, 4079, 4087, 4099, 4111, 4143, 4177, 4227, 4231, 4259, 4273, 4283, 4289, 4341, 4373, 4397, 4423, 4457, 4481, 4507, 4517, 4519, 4583, 4603, 4621, 4643, 4713, 4759, 4787, 4801, 4813, 4817, 4843, 4861, 4871, 4889, 4987, 4999]

private def vertices_0 : List ℕ := [3, 5, 17, 19, 31, 71, 107, 269, 1597, 2447, 59997151, 218628097, 907018241, 1163558287, 1709178881, 3304062977, 3719823361, 73908431767, 854051782657, 1149633036289, 1708103565313, 6512411462861, 7464222720001, 65124114628609, 72984420155393, 130248229257217, 157129325936641, 1033412632117249]
private theorem ordinary_0 : ∀ p ∈ vertices_0, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 31), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 269), by decide, by decide⟩
  · exact ⟨prime_1597, by decide, by decide⟩
  · exact ⟨prime_2447, by decide, by decide⟩
  · exact ⟨prime_59997151, by decide, by decide⟩
  · exact ⟨prime_218628097, by decide, by decide⟩
  · exact ⟨prime_907018241, by decide, by decide⟩
  · exact ⟨prime_1163558287, by decide, by decide⟩
  · exact ⟨prime_1709178881, by decide, by decide⟩
  · exact ⟨prime_3304062977, by decide, by decide⟩
  · exact ⟨prime_3719823361, by decide, by decide⟩
  · exact ⟨prime_73908431767, by decide, by decide⟩
  · exact ⟨prime_854051782657, by decide, by decide⟩
  · exact ⟨prime_1149633036289, by decide, by decide⟩
  · exact ⟨prime_1708103565313, by decide, by decide⟩
  · exact ⟨prime_6512411462861, by decide, by decide⟩
  · exact ⟨prime_7464222720001, by decide, by decide⟩
  · exact ⟨prime_65124114628609, by decide, by decide⟩
  · exact ⟨prime_72984420155393, by decide, by decide⟩
  · exact ⟨prime_130248229257217, by decide, by decide⟩
  · exact ⟨prime_157129325936641, by decide, by decide⟩
  · exact ⟨prime_1033412632117249, by decide, by decide⟩

private def divisors_0 : List ℕ := [9, 19, 37, 73, 107, 109, 113, 129, 137, 139, 163, 173]
set_option maxHeartbeats 1200000 in
private theorem exclusions_0 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_0, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_0, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 7464222720001) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 9) (q := 7464222720001) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 1708103565313) (p := 2447) (r := 3)
      [854051782657, 1163558287, 2447] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 19) (q := 1708103565313) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 1033412632117249) (p := 1033412632117249) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 37) (q := 1033412632117249) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_0 (q := 130248229257217) (p := 5) (s := 6512411462861) (r := 3)
      [65124114628609, 5] [65124114628609, 6512411462861] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 73) (q := 130248229257217) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_0 (q := 1149633036289) (p := 19) (s := 1149633036289) (r := 5)
      [19] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 107) (q := 1149633036289) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 157129325936641) (p := 17) (r := 3)
      [73908431767, 1597, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 109) (q := 157129325936641) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 72984420155393) (p := 72984420155393) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 113) (q := 72984420155393) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 3719823361) (p := 59997151) (r := 31)
      [59997151] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 129) (q := 3719823361) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 3304062977) (p := 269) (r := 3)
      [269] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 137) (q := 3304062977) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 218628097) (p := 218628097) (r := 19)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 139) (q := 218628097) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 1709178881) (p := 71) (r := 3)
      [71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 163) (q := 1709178881) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_0 (q := 907018241) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 173) (q := 907018241) (by decide +kernel)

private def vertices_1 : List ℕ := [3, 5, 7, 17, 19, 97, 233, 525379, 100139009, 103284737, 404226049, 745537537, 1247281153, 4153409537, 11026825217, 11975262209, 28694806529, 37641781249, 66885517313, 647850098689]
private theorem ordinary_1 : ∀ p ∈ vertices_1, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 97), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 233), by decide, by decide⟩
  · exact ⟨prime_525379, by decide, by decide⟩
  · exact ⟨prime_100139009, by decide, by decide⟩
  · exact ⟨prime_103284737, by decide, by decide⟩
  · exact ⟨prime_404226049, by decide, by decide⟩
  · exact ⟨prime_745537537, by decide, by decide⟩
  · exact ⟨prime_1247281153, by decide, by decide⟩
  · exact ⟨prime_4153409537, by decide, by decide⟩
  · exact ⟨prime_11026825217, by decide, by decide⟩
  · exact ⟨prime_11975262209, by decide, by decide⟩
  · exact ⟨prime_28694806529, by decide, by decide⟩
  · exact ⟨prime_37641781249, by decide, by decide⟩
  · exact ⟨prime_66885517313, by decide, by decide⟩
  · exact ⟨prime_647850098689, by decide, by decide⟩

private def divisors_1 : List ℕ := [183, 191, 193, 197, 227, 229, 233, 237, 239, 251, 257, 267]
set_option maxHeartbeats 1200000 in
private theorem exclusions_1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_1, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_1, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_1 (q := 1247281153) (p := 233) (r := 3)
      [233] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 183) (q := 1247281153) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_1 (q := 100139009) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 191) (q := 100139009) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_1 (q := 37641781249) (p := 37641781249) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 193) (q := 37641781249) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_1 (q := 103284737) (p := 103284737) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 197) (q := 103284737) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_1 (q := 66885517313) (p := 66885517313) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 227) (q := 66885517313) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_1 (q := 28694806529) (p := 5) (s := 28694806529) (r := 3)
      [5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 229) (q := 28694806529) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_1 (q := 4153409537) (p := 5) (s := 4153409537) (r := 3)
      [19, 5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 233) (q := 4153409537) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_1 (q := 745537537) (p := 97) (r := 7)
      [97] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 237) (q := 745537537) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_1 (q := 11026825217) (p := 11026825217) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 239) (q := 11026825217) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_1 (q := 11975262209) (p := 11975262209) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 251) (q := 11975262209) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_1 (q := 404226049) (p := 404226049) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 257) (q := 404226049) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_1 (q := 647850098689) (p := 525379) (s := 647850098689) (r := 5)
      [525379] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 267) (q := 647850098689) (by decide +kernel)

private def vertices_2 : List ℕ := [3, 5, 7, 17, 41, 349, 557, 175069, 1561589, 116885539, 228322309, 234356737, 290455553, 399507457, 702010357, 12522618881, 26400522241, 28981067777, 36000746011, 37115121469, 55824089089, 93612146689, 130573926401, 1368028348417, 1450799792129, 1558835101697]
private theorem ordinary_2 : ∀ p ∈ vertices_2, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 41), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 349), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 557), by decide, by decide⟩
  · exact ⟨prime_175069, by decide, by decide⟩
  · exact ⟨prime_1561589, by decide, by decide⟩
  · exact ⟨prime_116885539, by decide, by decide⟩
  · exact ⟨prime_228322309, by decide, by decide⟩
  · exact ⟨prime_234356737, by decide, by decide⟩
  · exact ⟨prime_290455553, by decide, by decide⟩
  · exact ⟨prime_399507457, by decide, by decide⟩
  · exact ⟨prime_702010357, by decide, by decide⟩
  · exact ⟨prime_12522618881, by decide, by decide⟩
  · exact ⟨prime_26400522241, by decide, by decide⟩
  · exact ⟨prime_28981067777, by decide, by decide⟩
  · exact ⟨prime_36000746011, by decide, by decide⟩
  · exact ⟨prime_37115121469, by decide, by decide⟩
  · exact ⟨prime_55824089089, by decide, by decide⟩
  · exact ⟨prime_93612146689, by decide, by decide⟩
  · exact ⟨prime_130573926401, by decide, by decide⟩
  · exact ⟨prime_1368028348417, by decide, by decide⟩
  · exact ⟨prime_1450799792129, by decide, by decide⟩
  · exact ⟨prime_1558835101697, by decide, by decide⟩

private def divisors_2 : List ℕ := [271, 277, 281, 293, 331, 373, 381, 389, 401, 447, 457, 467]
set_option maxHeartbeats 1200000 in
private theorem exclusions_2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_2, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_2, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_2 (q := 1450799792129) (p := 5) (s := 1450799792129) (r := 3)
      [5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 271) (q := 1450799792129) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_2 (q := 290455553) (p := 1561589) (r := 3)
      [1561589] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 277) (q := 290455553) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_2 (q := 12522618881) (p := 12522618881) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 281) (q := 12522618881) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_2 (q := 130573926401) (p := 702010357) (r := 7)
      [702010357] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 293) (q := 130573926401) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_2 (q := 28981067777) (p := 28981067777) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 331) (q := 28981067777) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_2 (q := 26400522241) (p := 557) (r := 3)
      [557] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 373) (q := 26400522241) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_2 (q := 399507457) (p := 175069) (s := 399507457) (r := 7)
      [175069] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 381) (q := 399507457) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_2 (q := 93612146689) (p := 228322309) (s := 93612146689) (r := 5)
      [228322309] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 389) (q := 93612146689) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_2 (q := 1368028348417) (p := 17) (r := 3)
      [36000746011, 116885539, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 401) (q := 1368028348417) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_2 (q := 234356737) (p := 41) (s := 234356737) (r := 7)
      [41] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 447) (q := 234356737) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_2 (q := 1558835101697) (p := 37115121469) (s := 1558835101697) (r := 7)
      [37115121469] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 457) (q := 1558835101697) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_2 (q := 55824089089) (p := 349) (r := 5)
      [349] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 467) (q := 55824089089) (by decide +kernel)

private def vertices_3 : List ℕ := [3, 5, 7, 11, 13, 19, 71, 283, 337, 593, 6791, 801337, 2011019, 11904187, 84462797, 336068609, 844627969, 894959617, 2737963009, 5475926017, 8167882753, 10951852033, 17762353153, 25638731777, 31824805889, 140275351553, 227242147841, 408013504513, 1006032125953]
private theorem ordinary_3 : ∀ p ∈ vertices_3, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 283), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 337), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 593), by decide, by decide⟩
  · exact ⟨prime_6791, by decide, by decide⟩
  · exact ⟨prime_801337, by decide, by decide⟩
  · exact ⟨prime_2011019, by decide, by decide⟩
  · exact ⟨prime_11904187, by decide, by decide⟩
  · exact ⟨prime_84462797, by decide, by decide⟩
  · exact ⟨prime_336068609, by decide, by decide⟩
  · exact ⟨prime_844627969, by decide, by decide⟩
  · exact ⟨prime_894959617, by decide, by decide⟩
  · exact ⟨prime_2737963009, by decide, by decide⟩
  · exact ⟨prime_5475926017, by decide, by decide⟩
  · exact ⟨prime_8167882753, by decide, by decide⟩
  · exact ⟨prime_10951852033, by decide, by decide⟩
  · exact ⟨prime_17762353153, by decide, by decide⟩
  · exact ⟨prime_25638731777, by decide, by decide⟩
  · exact ⟨prime_31824805889, by decide, by decide⟩
  · exact ⟨prime_140275351553, by decide, by decide⟩
  · exact ⟨prime_227242147841, by decide, by decide⟩
  · exact ⟨prime_408013504513, by decide, by decide⟩
  · exact ⟨prime_1006032125953, by decide, by decide⟩

private def divisors_3 : List ℕ := [471, 487, 491, 499, 523, 537, 569, 577, 601, 633, 641, 659]
set_option maxHeartbeats 1200000 in
private theorem exclusions_3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_3, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_3, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_3 (q := 1006032125953) (p := 71) (r := 3)
      [801337, 6791, 283, 71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 471) (q := 1006032125953) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_3 (q := 227242147841) (p := 227242147841) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 487) (q := 227242147841) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_3 (q := 17762353153) (p := 593) (r := 3)
      [593] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 491) (q := 17762353153) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_3 (q := 25638731777) (p := 11) (s := 25638731777) (r := 3)
      [11] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 499) (q := 25638731777) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_3 (q := 408013504513) (p := 408013504513) (r := 11)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 523) (q := 408013504513) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_3 (q := 844627969) (p := 2011019) (r := 11)
      [84462797, 2011019] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 537) (q := 844627969) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_3 (q := 894959617) (p := 894959617) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 569) (q := 894959617) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_3 (q := 8167882753) (p := 8167882753) (r := 19)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 577) (q := 8167882753) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_3 (q := 31824805889) (p := 5) (s := 31824805889) (r := 3)
      [5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 601) (q := 31824805889) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_3 (q := 10951852033) (p := 337) (r := 13)
      [5475926017, 2737963009, 11904187, 337] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 633) (q := 10951852033) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_3 (q := 336068609) (p := 5) (s := 336068609) (r := 3)
      [5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 641) (q := 336068609) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_3 (q := 140275351553) (p := 140275351553) (r := 13)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 659) (q := 140275351553) (by decide +kernel)

private def vertices_4 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 227, 827, 1097, 1637, 6581, 10789, 65809, 218623, 27474053, 537133057, 862978049, 1074266113, 1651681963, 1856031029, 4231004161, 4241489921, 8317304833, 9910091777, 15042871297, 19028508673, 147188088833, 1057937686529, 2351767748609, 3208223653889]
private theorem ordinary_4 : ∀ p ∈ vertices_4, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 227), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 827), by decide, by decide⟩
  · exact ⟨prime_1097, by decide, by decide⟩
  · exact ⟨prime_1637, by decide, by decide⟩
  · exact ⟨prime_6581, by decide, by decide⟩
  · exact ⟨prime_10789, by decide, by decide⟩
  · exact ⟨prime_65809, by decide, by decide⟩
  · exact ⟨prime_218623, by decide, by decide⟩
  · exact ⟨prime_27474053, by decide, by decide⟩
  · exact ⟨prime_537133057, by decide, by decide⟩
  · exact ⟨prime_862978049, by decide, by decide⟩
  · exact ⟨prime_1074266113, by decide, by decide⟩
  · exact ⟨prime_1651681963, by decide, by decide⟩
  · exact ⟨prime_1856031029, by decide, by decide⟩
  · exact ⟨prime_4231004161, by decide, by decide⟩
  · exact ⟨prime_4241489921, by decide, by decide⟩
  · exact ⟨prime_8317304833, by decide, by decide⟩
  · exact ⟨prime_9910091777, by decide, by decide⟩
  · exact ⟨prime_15042871297, by decide, by decide⟩
  · exact ⟨prime_19028508673, by decide, by decide⟩
  · exact ⟨prime_147188088833, by decide, by decide⟩
  · exact ⟨prime_1057937686529, by decide, by decide⟩
  · exact ⟨prime_2351767748609, by decide, by decide⟩
  · exact ⟨prime_3208223653889, by decide, by decide⟩

private def divisors_4 : List ℕ := [661, 683, 727, 733, 761, 769, 789, 797, 807, 809, 811, 823]
set_option maxHeartbeats 1200000 in
private theorem exclusions_4 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_4, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_4, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_4 (q := 8317304833) (p := 19) (s := 10789) (r := 5)
      [19] [10789] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 661) (q := 8317304833) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_4 (q := 1074266113) (p := 1097) (r := 3)
      [537133057, 65809, 6581, 1097] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 683) (q := 1074266113) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_4 (q := 9910091777) (p := 227) (s := 9910091777) (r := 3)
      [1651681963, 227] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 727) (q := 9910091777) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_4 (q := 147188088833) (p := 827) (r := 3)
      [827] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 733) (q := 147188088833) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_4 (q := 3208223653889) (p := 1637) (r := 3)
      [1637] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 761) (q := 3208223653889) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_4 (q := 1057937686529) (p := 1856031029) (r := 3)
      [1856031029] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 769) (q := 1057937686529) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_4 (q := 19028508673) (p := 218623) (s := 19028508673) (r := 7)
      [218623] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 789) (q := 19028508673) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_4 (q := 15042871297) (p := 13) (s := 15042871297) (r := 7)
      [13] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 797) (q := 15042871297) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_4 (q := 4231004161) (p := 11) (s := 27474053) (r := 3)
      [11] [27474053] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 807) (q := 4231004161) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_4 (q := 4241489921) (p := 4241489921) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 809) (q := 4241489921) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_4 (q := 2351767748609) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 811) (q := 2351767748609) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_4 (q := 862978049) (p := 862978049) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 823) (q := 862978049) (by decide +kernel)

private def vertices_5 : List ℕ := [3, 5, 7, 11, 13, 17, 191, 307, 20089, 50993, 239699, 4536341, 11002363, 24993799, 81177259, 433586177, 487063553, 1890770183, 1931476993, 6755450881, 12668895233, 26981957633, 34719399937, 79157526529, 175506456577, 499913850881, 692021886977, 738234204161]
private theorem ordinary_5 : ∀ p ∈ vertices_5, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 191), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 307), by decide, by decide⟩
  · exact ⟨prime_20089, by decide, by decide⟩
  · exact ⟨prime_50993, by decide, by decide⟩
  · exact ⟨prime_239699, by decide, by decide⟩
  · exact ⟨prime_4536341, by decide, by decide⟩
  · exact ⟨prime_11002363, by decide, by decide⟩
  · exact ⟨prime_24993799, by decide, by decide⟩
  · exact ⟨prime_81177259, by decide, by decide⟩
  · exact ⟨prime_433586177, by decide, by decide⟩
  · exact ⟨prime_487063553, by decide, by decide⟩
  · exact ⟨prime_1890770183, by decide, by decide⟩
  · exact ⟨prime_1931476993, by decide, by decide⟩
  · exact ⟨prime_6755450881, by decide, by decide⟩
  · exact ⟨prime_12668895233, by decide, by decide⟩
  · exact ⟨prime_26981957633, by decide, by decide⟩
  · exact ⟨prime_34719399937, by decide, by decide⟩
  · exact ⟨prime_79157526529, by decide, by decide⟩
  · exact ⟨prime_175506456577, by decide, by decide⟩
  · exact ⟨prime_499913850881, by decide, by decide⟩
  · exact ⟨prime_692021886977, by decide, by decide⟩
  · exact ⟨prime_738234204161, by decide, by decide⟩

private def divisors_5 : List ℕ := [827, 849, 853, 859, 863, 919, 921, 929, 951, 977, 983, 1013]
set_option maxHeartbeats 1200000 in
private theorem exclusions_5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_5, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_5, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_5 (q := 433586177) (p := 433586177) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 827) (q := 433586177) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_5 (q := 34719399937) (p := 50993) (r := 3)
      [50993] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 849) (q := 34719399937) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_5 (q := 79157526529) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 853) (q := 79157526529) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_5 (q := 6755450881) (p := 11) (s := 191) (r := 3)
      [307, 11] [11002363, 191] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 859) (q := 6755450881) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_5 (q := 12668895233) (p := 12668895233) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 863) (q := 12668895233) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_5 (q := 26981957633) (p := 239699) (r := 5)
      [239699] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 919) (q := 26981957633) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_5 (q := 1931476993) (p := 20089) (r := 7)
      [20089] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 921) (q := 1931476993) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_5 (q := 487063553) (p := 5) (s := 487063553) (r := 3)
      [81177259, 5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 929) (q := 487063553) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_5 (q := 175506456577) (p := 24993799) (r := 5)
      [24993799] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 951) (q := 175506456577) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_5 (q := 692021886977) (p := 1890770183) (r := 3)
      [1890770183] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 977) (q := 692021886977) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_5 (q := 499913850881) (p := 4536341) (r := 3)
      [4536341] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 983) (q := 499913850881) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_5 (q := 738234204161) (p := 13) (s := 738234204161) (r := 7)
      [13] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1013) (q := 738234204161) (by decide +kernel)

private def vertices_6 : List ℕ := [3, 5, 7, 13, 17, 23, 103, 337, 673, 4649, 870967, 57531527, 619184129, 638058497, 2017984513, 3148349441, 11461925719, 34574696449, 81188093953, 87737499649, 142777778177, 1214030282753, 2361156698113, 2560071565313, 2617579143169]
private theorem ordinary_6 : ∀ p ∈ vertices_6, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 103), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 337), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 673), by decide, by decide⟩
  · exact ⟨prime_4649, by decide, by decide⟩
  · exact ⟨prime_870967, by decide, by decide⟩
  · exact ⟨prime_57531527, by decide, by decide⟩
  · exact ⟨prime_619184129, by decide, by decide⟩
  · exact ⟨prime_638058497, by decide, by decide⟩
  · exact ⟨prime_2017984513, by decide, by decide⟩
  · exact ⟨prime_3148349441, by decide, by decide⟩
  · exact ⟨prime_11461925719, by decide, by decide⟩
  · exact ⟨prime_34574696449, by decide, by decide⟩
  · exact ⟨prime_81188093953, by decide, by decide⟩
  · exact ⟨prime_87737499649, by decide, by decide⟩
  · exact ⟨prime_142777778177, by decide, by decide⟩
  · exact ⟨prime_1214030282753, by decide, by decide⟩
  · exact ⟨prime_2361156698113, by decide, by decide⟩
  · exact ⟨prime_2560071565313, by decide, by decide⟩
  · exact ⟨prime_2617579143169, by decide, by decide⟩

private def divisors_6 : List ℕ := [1033, 1041, 1103, 1129, 1137, 1181, 1193, 1201, 1217, 1229, 1283, 1303]
set_option maxHeartbeats 1200000 in
private theorem exclusions_6 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_6, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_6, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_6 (q := 87737499649) (p := 87737499649) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1033) (q := 87737499649) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_6 (q := 2617579143169) (p := 4649) (r := 5)
      [4649] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1041) (q := 2617579143169) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_6 (q := 2361156698113) (p := 870967) (s := 2361156698113) (r := 103)
      [11461925719, 870967] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1103) (q := 2361156698113) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_6 (q := 1214030282753) (p := 57531527) (r := 3)
      [57531527] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1129) (q := 1214030282753) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_6 (q := 34574696449) (p := 34574696449) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1137) (q := 34574696449) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_6 (q := 619184129) (p := 5) (s := 619184129) (r := 3)
      [5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1181) (q := 619184129) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_6 (q := 2560071565313) (p := 2560071565313) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1193) (q := 2560071565313) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_6 (q := 3148349441) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1201) (q := 3148349441) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_6 (q := 638058497) (p := 638058497) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1217) (q := 638058497) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_6 (q := 81188093953) (p := 337) (r := 13)
      [673, 337] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1229) (q := 81188093953) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_6 (q := 2017984513) (p := 13) (s := 2017984513) (r := 7)
      [13] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1283) (q := 2017984513) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_6 (q := 142777778177) (p := 142777778177) (r := 23)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1303) (q := 142777778177) (by decide +kernel)

private def vertices_7 : List ℕ := [3, 5, 7, 11, 23, 97, 137, 317, 643, 1399, 2797, 5807, 34841, 109139, 27467459, 195464099, 2338848769, 4300210177, 26973044737, 30658265089, 44017647617, 82058936321, 111101607937, 130086862849, 222203215873, 603933638657, 728799117313, 977669718017, 2954088677377]
private theorem ordinary_7 : ∀ p ∈ vertices_7, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 97), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 137), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 317), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 643), by decide, by decide⟩
  · exact ⟨prime_1399, by decide, by decide⟩
  · exact ⟨prime_2797, by decide, by decide⟩
  · exact ⟨prime_5807, by decide, by decide⟩
  · exact ⟨prime_34841, by decide, by decide⟩
  · exact ⟨prime_109139, by decide, by decide⟩
  · exact ⟨prime_27467459, by decide, by decide⟩
  · exact ⟨prime_195464099, by decide, by decide⟩
  · exact ⟨prime_2338848769, by decide, by decide⟩
  · exact ⟨prime_4300210177, by decide, by decide⟩
  · exact ⟨prime_26973044737, by decide, by decide⟩
  · exact ⟨prime_30658265089, by decide, by decide⟩
  · exact ⟨prime_44017647617, by decide, by decide⟩
  · exact ⟨prime_82058936321, by decide, by decide⟩
  · exact ⟨prime_111101607937, by decide, by decide⟩
  · exact ⟨prime_130086862849, by decide, by decide⟩
  · exact ⟨prime_222203215873, by decide, by decide⟩
  · exact ⟨prime_603933638657, by decide, by decide⟩
  · exact ⟨prime_728799117313, by decide, by decide⟩
  · exact ⟨prime_977669718017, by decide, by decide⟩
  · exact ⟨prime_2954088677377, by decide, by decide⟩

private def divisors_7 : List ℕ := [1307, 1321, 1329, 1361, 1367, 1423, 1427, 1439, 1451, 1487, 1493, 1559]
set_option maxHeartbeats 1200000 in
private theorem exclusions_7 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_7, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_7, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_7 (q := 2954088677377) (p := 1399) (r := 5)
      [2797, 1399] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1307) (q := 2954088677377) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_7 (q := 603933638657) (p := 643) (s := 603933638657) (r := 7)
      [643] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1321) (q := 603933638657) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_7 (q := 30658265089) (p := 5) (s := 317) (r := 3)
      [5] [317] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1329) (q := 30658265089) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_7 (q := 82058936321) (p := 11) (s := 82058936321) (r := 3)
      [11] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1361) (q := 82058936321) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_7 (q := 4300210177) (p := 195464099) (r := 5)
      [195464099] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1367) (q := 4300210177) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_7 (q := 44017647617) (p := 23) (s := 44017647617) (r := 3)
      [23] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1423) (q := 44017647617) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_7 (q := 222203215873) (p := 5807) (r := 11)
      [111101607937, 34841, 5807] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1427) (q := 222203215873) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_7 (q := 728799117313) (p := 97) (r := 7)
      [97] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1439) (q := 728799117313) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_7 (q := 130086862849) (p := 130086862849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1451) (q := 130086862849) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_7 (q := 2338848769) (p := 109139) (s := 2338848769) (r := 5)
      [109139] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1487) (q := 2338848769) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_7 (q := 977669718017) (p := 137) (s := 977669718017) (r := 3)
      [137] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1493) (q := 977669718017) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_7 (q := 26973044737) (p := 27467459) (r := 3)
      [27467459] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1559) (q := 26973044737) (by decide +kernel)

private def vertices_8 : List ℕ := [3, 5, 7, 13, 71, 149, 283, 3947, 7949, 10579061, 11651611, 442761217, 839385089, 885522433, 6022496257, 13966508033, 20925382657, 29305077761, 67989667841, 95410367147, 127222153217, 211131826177, 376180310017, 429603684353, 572462202881]
private theorem ordinary_8 : ∀ p ∈ vertices_8, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 149), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 283), by decide, by decide⟩
  · exact ⟨prime_3947, by decide, by decide⟩
  · exact ⟨prime_7949, by decide, by decide⟩
  · exact ⟨prime_10579061, by decide, by decide⟩
  · exact ⟨prime_11651611, by decide, by decide⟩
  · exact ⟨prime_442761217, by decide, by decide⟩
  · exact ⟨prime_839385089, by decide, by decide⟩
  · exact ⟨prime_885522433, by decide, by decide⟩
  · exact ⟨prime_6022496257, by decide, by decide⟩
  · exact ⟨prime_13966508033, by decide, by decide⟩
  · exact ⟨prime_20925382657, by decide, by decide⟩
  · exact ⟨prime_29305077761, by decide, by decide⟩
  · exact ⟨prime_67989667841, by decide, by decide⟩
  · exact ⟨prime_95410367147, by decide, by decide⟩
  · exact ⟨prime_127222153217, by decide, by decide⟩
  · exact ⟨prime_211131826177, by decide, by decide⟩
  · exact ⟨prime_376180310017, by decide, by decide⟩
  · exact ⟨prime_429603684353, by decide, by decide⟩
  · exact ⟨prime_572462202881, by decide, by decide⟩

private def divisors_8 : List ℕ := [1567, 1597, 1601, 1607, 1613, 1621, 1627, 1637, 1641, 1663, 1667, 1689]
set_option maxHeartbeats 1200000 in
private theorem exclusions_8 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_8, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_8, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 13966508033) (p := 13966508033) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1567) (q := 13966508033) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_8 (q := 29305077761) (p := 3947) (s := 29305077761) (r := 3)
      [3947] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1597) (q := 29305077761) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 839385089) (p := 839385089) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1601) (q := 839385089) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 127222153217) (p := 127222153217) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1607) (q := 127222153217) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 429603684353) (p := 429603684353) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1613) (q := 429603684353) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 67989667841) (p := 67989667841) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1621) (q := 67989667841) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 376180310017) (p := 71) (r := 3)
      [283, 71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1627) (q := 376180310017) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 211131826177) (p := 149) (r := 5)
      [149] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1637) (q := 211131826177) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 6022496257) (p := 7949) (r := 5)
      [7949] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1641) (q := 6022496257) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 20925382657) (p := 10579061) (r := 13)
      [10579061] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1663) (q := 20925382657) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_8 (q := 572462202881) (p := 95410367147) (s := 572462202881) (r := 3)
      [95410367147] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1667) (q := 572462202881) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_8 (q := 885522433) (p := 11651611) (r := 7)
      [442761217, 11651611] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1689) (q := 885522433) (by decide +kernel)

private def vertices_9 : List ℕ := [3, 5, 17, 59, 71, 827, 1019, 28619, 32603, 77594507, 222437603, 896008193, 997931141, 1863319553, 1963982849, 2782396417, 3103780279, 23917756417, 24830242231, 47835512833, 153681395713, 199672987649, 260994236417, 347623391233, 2143750717441, 2328126554113, 4190279565313]
private theorem ordinary_9 : ∀ p ∈ vertices_9, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 59), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 827), by decide, by decide⟩
  · exact ⟨prime_1019, by decide, by decide⟩
  · exact ⟨prime_28619, by decide, by decide⟩
  · exact ⟨prime_32603, by decide, by decide⟩
  · exact ⟨prime_77594507, by decide, by decide⟩
  · exact ⟨prime_222437603, by decide, by decide⟩
  · exact ⟨prime_896008193, by decide, by decide⟩
  · exact ⟨prime_997931141, by decide, by decide⟩
  · exact ⟨prime_1863319553, by decide, by decide⟩
  · exact ⟨prime_1963982849, by decide, by decide⟩
  · exact ⟨prime_2782396417, by decide, by decide⟩
  · exact ⟨prime_3103780279, by decide, by decide⟩
  · exact ⟨prime_23917756417, by decide, by decide⟩
  · exact ⟨prime_24830242231, by decide, by decide⟩
  · exact ⟨prime_47835512833, by decide, by decide⟩
  · exact ⟨prime_153681395713, by decide, by decide⟩
  · exact ⟨prime_199672987649, by decide, by decide⟩
  · exact ⟨prime_260994236417, by decide, by decide⟩
  · exact ⟨prime_347623391233, by decide, by decide⟩
  · exact ⟨prime_2143750717441, by decide, by decide⟩
  · exact ⟨prime_2328126554113, by decide, by decide⟩
  · exact ⟨prime_4190279565313, by decide, by decide⟩

private def divisors_9 : List ℕ := [1699, 1709, 1721, 1747, 1769, 1777, 1789, 1851, 1873, 1879, 1889, 1893]
set_option maxHeartbeats 1200000 in
private theorem exclusions_9 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_9, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_9, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 260994236417) (p := 260994236417) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1699) (q := 260994236417) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 896008193) (p := 896008193) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1709) (q := 896008193) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 4190279565313) (p := 71) (r := 3)
      [222437603, 71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1721) (q := 4190279565313) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 199672987649) (p := 199672987649) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1747) (q := 199672987649) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 2782396417) (p := 28619) (r := 3)
      [28619] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1769) (q := 2782396417) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 1863319553) (p := 1863319553) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1777) (q := 1863319553) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_9 (q := 47835512833) (p := 59) (s := 32603) (r := 3)
      [23917756417, 59] [23917756417, 32603] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1789) (q := 47835512833) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 2328126554113) (p := 827) (r := 3)
      [827] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1851) (q := 2328126554113) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 1963982849) (p := 1963982849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1873) (q := 1963982849) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 153681395713) (p := 997931141) (r := 3)
      [997931141] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1879) (q := 153681395713) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 347623391233) (p := 77594507) (r := 3)
      [24830242231, 3103780279, 77594507] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1889) (q := 347623391233) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_9 (q := 2143750717441) (p := 17) (r := 3)
      [1019, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1893) (q := 2143750717441) (by decide +kernel)

private def vertices_10 : List ℕ := [3, 5, 17, 29, 71, 2789, 6173, 28649, 258637, 595951, 118509253, 1116209153, 1122500609, 2999451649, 3081240577, 6162481153, 8711569409, 9574023169, 53461123073, 75384225793, 630133358593, 1633919434753, 1687327604737, 2457033768961]
private theorem ordinary_10 : ∀ p ∈ vertices_10, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 29), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨prime_2789, by decide, by decide⟩
  · exact ⟨prime_6173, by decide, by decide⟩
  · exact ⟨prime_28649, by decide, by decide⟩
  · exact ⟨prime_258637, by decide, by decide⟩
  · exact ⟨prime_595951, by decide, by decide⟩
  · exact ⟨prime_118509253, by decide, by decide⟩
  · exact ⟨prime_1116209153, by decide, by decide⟩
  · exact ⟨prime_1122500609, by decide, by decide⟩
  · exact ⟨prime_2999451649, by decide, by decide⟩
  · exact ⟨prime_3081240577, by decide, by decide⟩
  · exact ⟨prime_6162481153, by decide, by decide⟩
  · exact ⟨prime_8711569409, by decide, by decide⟩
  · exact ⟨prime_9574023169, by decide, by decide⟩
  · exact ⟨prime_53461123073, by decide, by decide⟩
  · exact ⟨prime_75384225793, by decide, by decide⟩
  · exact ⟨prime_630133358593, by decide, by decide⟩
  · exact ⟨prime_1633919434753, by decide, by decide⟩
  · exact ⟨prime_1687327604737, by decide, by decide⟩
  · exact ⟨prime_2457033768961, by decide, by decide⟩

private def divisors_10 : List ℕ := [1907, 1959, 1997, 2029, 2053, 2077, 2081, 2111, 2129, 2131, 2137, 2141]
set_option maxHeartbeats 1200000 in
private theorem exclusions_10 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_10, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_10, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 2999451649) (p := 2999451649) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1907) (q := 2999451649) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 6162481153) (p := 6173) (r := 3)
      [3081240577, 118509253, 6173] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1959) (q := 6162481153) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 75384225793) (p := 17) (r := 3)
      [595951, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 1997) (q := 75384225793) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_10 (q := 9574023169) (p := 29) (s := 9574023169) (r := 5)
      [29] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2029) (q := 9574023169) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 1633919434753) (p := 2789) (r := 3)
      [2789] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2053) (q := 1633919434753) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_10 (q := 8711569409) (p := 5) (s := 8711569409) (r := 3)
      [5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2077) (q := 8711569409) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 53461123073) (p := 53461123073) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2081) (q := 53461123073) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 2457033768961) (p := 71) (r := 3)
      [71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2111) (q := 2457033768961) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 1116209153) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2129) (q := 1116209153) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 630133358593) (p := 17) (r := 3)
      [258637, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2131) (q := 630133358593) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 1687327604737) (p := 28649) (r := 5)
      [28649] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2137) (q := 1687327604737) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_10 (q := 1122500609) (p := 1122500609) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2141) (q := 1122500609) (by decide +kernel)

private def vertices_11 : List ℕ := [3, 5, 17, 47, 131, 251, 1601, 122777, 222199, 1172832257, 1226309633, 1289224193, 4740926669, 4804575233, 8848408577, 8988393473, 47409266689, 48062791681, 96125583361, 600482775041, 838135185409, 1057434370049, 1175054712833]
private theorem ordinary_11 : ∀ p ∈ vertices_11, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 47), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 131), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 251), by decide, by decide⟩
  · exact ⟨prime_1601, by decide, by decide⟩
  · exact ⟨prime_122777, by decide, by decide⟩
  · exact ⟨prime_222199, by decide, by decide⟩
  · exact ⟨prime_1172832257, by decide, by decide⟩
  · exact ⟨prime_1226309633, by decide, by decide⟩
  · exact ⟨prime_1289224193, by decide, by decide⟩
  · exact ⟨prime_4740926669, by decide, by decide⟩
  · exact ⟨prime_4804575233, by decide, by decide⟩
  · exact ⟨prime_8848408577, by decide, by decide⟩
  · exact ⟨prime_8988393473, by decide, by decide⟩
  · exact ⟨prime_47409266689, by decide, by decide⟩
  · exact ⟨prime_48062791681, by decide, by decide⟩
  · exact ⟨prime_96125583361, by decide, by decide⟩
  · exact ⟨prime_600482775041, by decide, by decide⟩
  · exact ⟨prime_838135185409, by decide, by decide⟩
  · exact ⟨prime_1057434370049, by decide, by decide⟩
  · exact ⟨prime_1175054712833, by decide, by decide⟩

private def divisors_11 : List ℕ := [2143, 2153, 2157, 2161, 2237, 2239, 2251, 2291, 2339, 2411, 2459, 2467]
set_option maxHeartbeats 1200000 in
private theorem exclusions_11 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_11, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_11, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 8988393473) (p := 8988393473) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2143) (q := 8988393473) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 47409266689) (p := 4740926669) (r := 3)
      [4740926669] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2153) (q := 47409266689) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 96125583361) (p := 1601) (r := 3)
      [48062791681, 1601] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2157) (q := 96125583361) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 600482775041) (p := 600482775041) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2161) (q := 600482775041) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_11 (q := 1172832257) (p := 131) (s := 1172832257) (r := 3)
      [131] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2237) (q := 1172832257) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 1175054712833) (p := 122777) (r := 3)
      [122777] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2239) (q := 1175054712833) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 1057434370049) (p := 1057434370049) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2251) (q := 1057434370049) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 4804575233) (p := 251) (r := 3)
      [251] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2291) (q := 4804575233) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 1226309633) (p := 1226309633) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2339) (q := 1226309633) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 8848408577) (p := 222199) (r := 5)
      [222199] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2411) (q := 8848408577) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_11 (q := 1289224193) (p := 47) (s := 1289224193) (r := 3)
      [47] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2459) (q := 1289224193) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_11 (q := 838135185409) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2467) (q := 838135185409) (by decide +kernel)

private def vertices_12 : List ℕ := [3, 5, 7, 17, 23, 29, 97, 193, 577, 1153, 1307, 15259, 2528791, 3114299, 3431327, 5474213, 651952129, 888842923, 1303904257, 1336410113, 1395130369, 2607808513, 5333057537, 10887589303, 22915055617, 46590853121, 51542228993, 67408232449, 152426250241, 1036073828353, 1990861520897, 2968000135169]
private theorem ordinary_12 : ∀ p ∈ vertices_12, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 29), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 97), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 193), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 577), by decide, by decide⟩
  · exact ⟨prime_1153, by decide, by decide⟩
  · exact ⟨prime_1307, by decide, by decide⟩
  · exact ⟨prime_15259, by decide, by decide⟩
  · exact ⟨prime_2528791, by decide, by decide⟩
  · exact ⟨prime_3114299, by decide, by decide⟩
  · exact ⟨prime_3431327, by decide, by decide⟩
  · exact ⟨prime_5474213, by decide, by decide⟩
  · exact ⟨prime_651952129, by decide, by decide⟩
  · exact ⟨prime_888842923, by decide, by decide⟩
  · exact ⟨prime_1303904257, by decide, by decide⟩
  · exact ⟨prime_1336410113, by decide, by decide⟩
  · exact ⟨prime_1395130369, by decide, by decide⟩
  · exact ⟨prime_2607808513, by decide, by decide⟩
  · exact ⟨prime_5333057537, by decide, by decide⟩
  · exact ⟨prime_10887589303, by decide, by decide⟩
  · exact ⟨prime_22915055617, by decide, by decide⟩
  · exact ⟨prime_46590853121, by decide, by decide⟩
  · exact ⟨prime_51542228993, by decide, by decide⟩
  · exact ⟨prime_67408232449, by decide, by decide⟩
  · exact ⟨prime_152426250241, by decide, by decide⟩
  · exact ⟨prime_1036073828353, by decide, by decide⟩
  · exact ⟨prime_1990861520897, by decide, by decide⟩
  · exact ⟨prime_2968000135169, by decide, by decide⟩

private def divisors_12 : List ℕ := [2487, 2521, 2539, 2543, 2549, 2571, 2617, 2643, 2649, 2657, 2659, 2661]
set_option maxHeartbeats 1200000 in
private theorem exclusions_12 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_12, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_12, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_12 (q := 2607808513) (p := 577) (r := 17)
      [1303904257, 651952129, 3431327, 1153, 577] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2487) (q := 2607808513) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_12 (q := 67408232449) (p := 67408232449) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2521) (q := 67408232449) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_12 (q := 46590853121) (p := 46590853121) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2539) (q := 46590853121) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_12 (q := 5333057537) (p := 29) (s := 5333057537) (r := 3)
      [888842923, 29] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2543) (q := 5333057537) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_12 (q := 1336410113) (p := 1307) (s := 1336410113) (r := 3)
      [1307] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2549) (q := 1336410113) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_12 (q := 22915055617) (p := 5474213) (r := 3)
      [5474213] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2571) (q := 22915055617) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_12 (q := 1990861520897) (p := 2528791) (r := 7)
      [2528791] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2617) (q := 1990861520897) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_12 (q := 152426250241) (p := 3114299) (r := 5)
      [10887589303, 3114299] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2643) (q := 152426250241) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_12 (q := 1036073828353) (p := 97) (r := 7)
      [193, 97] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2649) (q := 1036073828353) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_12 (q := 51542228993) (p := 23) (s := 51542228993) (r := 3)
      [23] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2657) (q := 51542228993) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_12 (q := 2968000135169) (p := 2968000135169) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2659) (q := 2968000135169) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_12 (q := 1395130369) (p := 15259) (s := 1395130369) (r := 5)
      [15259] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2661) (q := 1395130369) (by decide +kernel)

private def vertices_13 : List ℕ := [3, 5, 7, 17, 71, 89, 197, 787, 51971, 61379, 1153756007, 1408761857, 2844786689, 44055920641, 66250080257, 79558082561, 86750055629, 185921437697, 200753545217, 867500556289, 1335258775553, 1438989680641, 1734054248449, 1948058124289]
private theorem ordinary_13 : ∀ p ∈ vertices_13, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 89), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 197), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 787), by decide, by decide⟩
  · exact ⟨prime_51971, by decide, by decide⟩
  · exact ⟨prime_61379, by decide, by decide⟩
  · exact ⟨prime_1153756007, by decide, by decide⟩
  · exact ⟨prime_1408761857, by decide, by decide⟩
  · exact ⟨prime_2844786689, by decide, by decide⟩
  · exact ⟨prime_44055920641, by decide, by decide⟩
  · exact ⟨prime_66250080257, by decide, by decide⟩
  · exact ⟨prime_79558082561, by decide, by decide⟩
  · exact ⟨prime_86750055629, by decide, by decide⟩
  · exact ⟨prime_185921437697, by decide, by decide⟩
  · exact ⟨prime_200753545217, by decide, by decide⟩
  · exact ⟨prime_867500556289, by decide, by decide⟩
  · exact ⟨prime_1335258775553, by decide, by decide⟩
  · exact ⟨prime_1438989680641, by decide, by decide⟩
  · exact ⟨prime_1734054248449, by decide, by decide⟩
  · exact ⟨prime_1948058124289, by decide, by decide⟩

private def divisors_13 : List ℕ := [2663, 2687, 2707, 2713, 2731, 2747, 2759, 2777, 2801, 2843, 2879, 2881]
set_option maxHeartbeats 1200000 in
private theorem exclusions_13 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_13, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_13, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 1734054248449) (p := 1734054248449) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2663) (q := 1734054248449) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 1408761857) (p := 1408761857) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2687) (q := 1408761857) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 185921437697) (p := 185921437697) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2707) (q := 185921437697) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 2844786689) (p := 2844786689) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2713) (q := 2844786689) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 1438989680641) (p := 89) (r := 3)
      [89] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2731) (q := 1438989680641) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 66250080257) (p := 197) (r := 3)
      [787, 197] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2747) (q := 66250080257) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 79558082561) (p := 79558082561) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2759) (q := 79558082561) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 1948058124289) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2777) (q := 1948058124289) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 44055920641) (p := 71) (r := 3)
      [51971, 71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2801) (q := 44055920641) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 867500556289) (p := 86750055629) (r := 3)
      [86750055629] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2843) (q := 867500556289) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 200753545217) (p := 1153756007) (r := 3)
      [1153756007] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2879) (q := 200753545217) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_13 (q := 1335258775553) (p := 61379) (r := 3)
      [61379] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2881) (q := 1335258775553) (by decide +kernel)

private def vertices_14 : List ℕ := [3, 5, 7, 17, 29, 107, 21521, 45953, 77699, 4009669, 5973889, 61112243, 170466143, 8181514241, 54208233473, 65798668289, 82687347917, 144179724289, 395557994497, 590149582849, 670533419009, 826873479169, 857957990401, 909291552769, 1653746958337, 1994995531777, 2236585869313]
private theorem ordinary_14 : ∀ p ∈ vertices_14, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 29), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨prime_21521, by decide, by decide⟩
  · exact ⟨prime_45953, by decide, by decide⟩
  · exact ⟨prime_77699, by decide, by decide⟩
  · exact ⟨prime_4009669, by decide, by decide⟩
  · exact ⟨prime_5973889, by decide, by decide⟩
  · exact ⟨prime_61112243, by decide, by decide⟩
  · exact ⟨prime_170466143, by decide, by decide⟩
  · exact ⟨prime_8181514241, by decide, by decide⟩
  · exact ⟨prime_54208233473, by decide, by decide⟩
  · exact ⟨prime_65798668289, by decide, by decide⟩
  · exact ⟨prime_82687347917, by decide, by decide⟩
  · exact ⟨prime_144179724289, by decide, by decide⟩
  · exact ⟨prime_395557994497, by decide, by decide⟩
  · exact ⟨prime_590149582849, by decide, by decide⟩
  · exact ⟨prime_670533419009, by decide, by decide⟩
  · exact ⟨prime_826873479169, by decide, by decide⟩
  · exact ⟨prime_857957990401, by decide, by decide⟩
  · exact ⟨prime_909291552769, by decide, by decide⟩
  · exact ⟨prime_1653746958337, by decide, by decide⟩
  · exact ⟨prime_1994995531777, by decide, by decide⟩
  · exact ⟨prime_2236585869313, by decide, by decide⟩

private def divisors_14 : List ℕ := [2887, 2913, 2957, 2987, 3011, 3041, 3049, 3061, 3117, 3121, 3153, 3167]
set_option maxHeartbeats 1200000 in
private theorem exclusions_14 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_14, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_14, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_14 (q := 670533419009) (p := 670533419009) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2887) (q := 670533419009) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_14 (q := 395557994497) (p := 77699) (r := 5)
      [77699] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2913) (q := 395557994497) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_14 (q := 144179724289) (p := 17) (r := 3)
      [21521, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2957) (q := 144179724289) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_14 (q := 1653746958337) (p := 82687347917) (r := 3)
      [826873479169, 82687347917] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 2987) (q := 1653746958337) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_14 (q := 909291552769) (p := 29) (s := 909291552769) (r := 5)
      [29] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3011) (q := 909291552769) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_14 (q := 54208233473) (p := 170466143) (s := 54208233473) (r := 3)
      [170466143] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3041) (q := 54208233473) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_14 (q := 1994995531777) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3049) (q := 1994995531777) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_14 (q := 65798668289) (p := 4009669) (r := 7)
      [4009669] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3061) (q := 65798668289) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_14 (q := 857957990401) (p := 45953) (r := 3)
      [5973889, 45953] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3117) (q := 857957990401) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_14 (q := 8181514241) (p := 8181514241) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3121) (q := 8181514241) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_14 (q := 590149582849) (p := 590149582849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3153) (q := 590149582849) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_14 (q := 2236585869313) (p := 29) (s := 61112243) (r := 3)
      [29] [61112243] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3167) (q := 2236585869313) (by decide +kernel)

private def vertices_15 : List ℕ := [3, 5, 7, 11, 23, 43, 107, 557, 2609, 3671, 12197, 14683, 670627, 26631071, 1318370947, 1729626113, 1767374849, 5059903489, 5226627073, 6817841153, 41007710209, 113379901441, 279566614529, 1214139334657, 1558918987777, 2039760027649, 2940794306561, 4079520055297]
private theorem ordinary_15 : ∀ p ∈ vertices_15, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 43), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 557), by decide, by decide⟩
  · exact ⟨prime_2609, by decide, by decide⟩
  · exact ⟨prime_3671, by decide, by decide⟩
  · exact ⟨prime_12197, by decide, by decide⟩
  · exact ⟨prime_14683, by decide, by decide⟩
  · exact ⟨prime_670627, by decide, by decide⟩
  · exact ⟨prime_26631071, by decide, by decide⟩
  · exact ⟨prime_1318370947, by decide, by decide⟩
  · exact ⟨prime_1729626113, by decide, by decide⟩
  · exact ⟨prime_1767374849, by decide, by decide⟩
  · exact ⟨prime_5059903489, by decide, by decide⟩
  · exact ⟨prime_5226627073, by decide, by decide⟩
  · exact ⟨prime_6817841153, by decide, by decide⟩
  · exact ⟨prime_41007710209, by decide, by decide⟩
  · exact ⟨prime_113379901441, by decide, by decide⟩
  · exact ⟨prime_279566614529, by decide, by decide⟩
  · exact ⟨prime_1214139334657, by decide, by decide⟩
  · exact ⟨prime_1558918987777, by decide, by decide⟩
  · exact ⟨prime_2039760027649, by decide, by decide⟩
  · exact ⟨prime_2940794306561, by decide, by decide⟩
  · exact ⟨prime_4079520055297, by decide, by decide⟩

private def divisors_15 : List ℕ := [3187, 3193, 3217, 3239, 3251, 3259, 3279, 3299, 3313, 3323, 3327, 3371]
set_option maxHeartbeats 1200000 in
private theorem exclusions_15 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_15, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_15, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 2940794306561) (p := 2940794306561) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3187) (q := 2940794306561) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 279566614529) (p := 279566614529) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3193) (q := 279566614529) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 5059903489) (p := 26631071) (r := 3)
      [26631071] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3217) (q := 5059903489) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 1558918987777) (p := 107) (r := 3)
      [12197, 107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3239) (q := 1558918987777) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 6817841153) (p := 6817841153) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3251) (q := 6817841153) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 41007710209) (p := 3671) (r := 3)
      [14683, 3671] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3259) (q := 41007710209) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 4079520055297) (p := 2039760027649) (r := 5)
      [2039760027649] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3279) (q := 4079520055297) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 1729626113) (p := 2609) (r := 3)
      [2609] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3299) (q := 1729626113) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 1214139334657) (p := 557) (r := 3)
      [670627, 557] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3313) (q := 1214139334657) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 5226627073) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3323) (q := 5226627073) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_15 (q := 113379901441) (p := 11) (s := 23) (r := 3)
      [43, 11] [1318370947, 23] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3327) (q := 113379901441) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_15 (q := 1767374849) (p := 1767374849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3371) (q := 1767374849) (by decide +kernel)

private def vertices_16 : List ℕ := [3, 5, 7, 17, 23, 41, 101, 181, 491, 587, 773, 809, 119099, 1849163777, 15128854529, 15388901377, 18145607681, 61230022657, 79341027329, 95483854849, 212210810881, 332123865089, 502965731329, 754150014977, 3635302367233]
private theorem ordinary_16 : ∀ p ∈ vertices_16, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 41), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 101), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 181), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 491), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 587), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 773), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 809), by decide, by decide⟩
  · exact ⟨prime_119099, by decide, by decide⟩
  · exact ⟨prime_1849163777, by decide, by decide⟩
  · exact ⟨prime_15128854529, by decide, by decide⟩
  · exact ⟨prime_15388901377, by decide, by decide⟩
  · exact ⟨prime_18145607681, by decide, by decide⟩
  · exact ⟨prime_61230022657, by decide, by decide⟩
  · exact ⟨prime_79341027329, by decide, by decide⟩
  · exact ⟨prime_95483854849, by decide, by decide⟩
  · exact ⟨prime_212210810881, by decide, by decide⟩
  · exact ⟨prime_332123865089, by decide, by decide⟩
  · exact ⟨prime_502965731329, by decide, by decide⟩
  · exact ⟨prime_754150014977, by decide, by decide⟩
  · exact ⟨prime_3635302367233, by decide, by decide⟩

private def divisors_16 : List ℕ := [3373, 3433, 3461, 3527, 3539, 3571, 3593, 3607, 3617, 3669, 3683, 3691]
set_option maxHeartbeats 1200000 in
private theorem exclusions_16 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_16, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_16, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_16 (q := 212210810881) (p := 809) (r := 3)
      [809] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3373) (q := 212210810881) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_16 (q := 754150014977) (p := 23) (s := 754150014977) (r := 3)
      [23] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3433) (q := 754150014977) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_16 (q := 18145607681) (p := 101) (s := 18145607681) (r := 3)
      [101] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3461) (q := 18145607681) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_16 (q := 1849163777) (p := 1849163777) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3527) (q := 1849163777) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_16 (q := 61230022657) (p := 181) (s := 61230022657) (r := 7)
      [181] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3539) (q := 61230022657) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_16 (q := 95483854849) (p := 95483854849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3571) (q := 95483854849) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_16 (q := 502965731329) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3593) (q := 502965731329) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_16 (q := 15128854529) (p := 773) (r := 3)
      [773] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3607) (q := 15128854529) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_16 (q := 3635302367233) (p := 119099) (r := 5)
      [119099] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3617) (q := 3635302367233) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_16 (q := 15388901377) (p := 491) (s := 15388901377) (r := 41)
      [491] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3669) (q := 15388901377) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_16 (q := 332123865089) (p := 5) (s := 332123865089) (r := 3)
      [5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3683) (q := 332123865089) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_16 (q := 79341027329) (p := 587) (r := 7)
      [587] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3691) (q := 79341027329) (by decide +kernel)

private def vertices_17 : List ℕ := [3, 5, 11, 17, 29, 107, 199, 241, 251, 397, 773, 4099, 13903, 231359, 280337, 205522313, 2003304449, 5965873153, 33179880653, 70152355841, 76043255809, 89345478461, 93944020993, 203520737281, 331798806529, 376244797441, 1284651614209, 2454444834817, 2569303228417, 3438901460993, 3752510095361]
private theorem ordinary_17 : ∀ p ∈ vertices_17, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_17, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 29), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 199), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 241), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 251), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 397), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 773), by decide, by decide⟩
  · exact ⟨prime_4099, by decide, by decide⟩
  · exact ⟨prime_13903, by decide, by decide⟩
  · exact ⟨prime_231359, by decide, by decide⟩
  · exact ⟨prime_280337, by decide, by decide⟩
  · exact ⟨prime_205522313, by decide, by decide⟩
  · exact ⟨prime_2003304449, by decide, by decide⟩
  · exact ⟨prime_5965873153, by decide, by decide⟩
  · exact ⟨prime_33179880653, by decide, by decide⟩
  · exact ⟨prime_70152355841, by decide, by decide⟩
  · exact ⟨prime_76043255809, by decide, by decide⟩
  · exact ⟨prime_89345478461, by decide, by decide⟩
  · exact ⟨prime_93944020993, by decide, by decide⟩
  · exact ⟨prime_203520737281, by decide, by decide⟩
  · exact ⟨prime_331798806529, by decide, by decide⟩
  · exact ⟨prime_376244797441, by decide, by decide⟩
  · exact ⟨prime_1284651614209, by decide, by decide⟩
  · exact ⟨prime_2454444834817, by decide, by decide⟩
  · exact ⟨prime_2569303228417, by decide, by decide⟩
  · exact ⟨prime_3438901460993, by decide, by decide⟩
  · exact ⟨prime_3752510095361, by decide, by decide⟩

private def divisors_17 : List ℕ := [3697, 3719, 3721, 3733, 3761, 3767, 3777, 3793, 3797, 3821, 3823, 3831]
set_option maxHeartbeats 1200000 in
private theorem exclusions_17 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_17, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_17, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_17 (q := 203520737281) (p := 29) (s := 280337) (r := 3)
      [29] [280337] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3697) (q := 203520737281) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_17 (q := 76043255809) (p := 251) (r := 3)
      [205522313, 251] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3719) (q := 76043255809) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_17 (q := 2569303228417) (p := 773) (r := 3)
      [1284651614209, 773] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3721) (q := 2569303228417) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_17 (q := 93944020993) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3733) (q := 93944020993) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_17 (q := 3438901460993) (p := 11) (s := 3438901460993) (r := 3)
      [13903, 11] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3761) (q := 3438901460993) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_17 (q := 331798806529) (p := 33179880653) (r := 3)
      [33179880653] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3767) (q := 331798806529) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_17 (q := 376244797441) (p := 241) (r := 11)
      [231359, 241] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3777) (q := 376244797441) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_17 (q := 5965873153) (p := 4099) (r := 5)
      [4099] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3793) (q := 5965873153) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_17 (q := 3752510095361) (p := 89345478461) (s := 3752510095361) (r := 3)
      [89345478461] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3797) (q := 3752510095361) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_17 (q := 2003304449) (p := 2003304449) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3821) (q := 2003304449) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_17 (q := 70152355841) (p := 199) (r := 5)
      [397, 199] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3823) (q := 70152355841) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_17 (q := 2454444834817) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3831) (q := 2454444834817) (by decide +kernel)

private def vertices_18 : List ℕ := [3, 5, 7, 17, 167, 197, 233, 307, 499, 997, 1993, 510233, 8186933, 6149156747, 6428295169, 10399252481, 24115150849, 25625100289, 61703454721, 87045439489, 101141446657, 188194226177, 254273912833, 382111580161, 430440972289, 550230294529]
private theorem ordinary_18 : ∀ p ∈ vertices_18, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_18, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 167), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 197), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 233), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 307), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 499), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 997), by decide, by decide⟩
  · exact ⟨prime_1993, by decide, by decide⟩
  · exact ⟨prime_510233, by decide, by decide⟩
  · exact ⟨prime_8186933, by decide, by decide⟩
  · exact ⟨prime_6149156747, by decide, by decide⟩
  · exact ⟨prime_6428295169, by decide, by decide⟩
  · exact ⟨prime_10399252481, by decide, by decide⟩
  · exact ⟨prime_24115150849, by decide, by decide⟩
  · exact ⟨prime_25625100289, by decide, by decide⟩
  · exact ⟨prime_61703454721, by decide, by decide⟩
  · exact ⟨prime_87045439489, by decide, by decide⟩
  · exact ⟨prime_101141446657, by decide, by decide⟩
  · exact ⟨prime_188194226177, by decide, by decide⟩
  · exact ⟨prime_254273912833, by decide, by decide⟩
  · exact ⟨prime_382111580161, by decide, by decide⟩
  · exact ⟨prime_430440972289, by decide, by decide⟩
  · exact ⟨prime_550230294529, by decide, by decide⟩

private def divisors_18 : List ℕ := [3833, 3891, 3923, 3943, 3953, 3967, 4019, 4021, 4049, 4073, 4079, 4087]
set_option maxHeartbeats 1200000 in
private theorem exclusions_18 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_18, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_18, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_18 (q := 24115150849) (p := 24115150849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3833) (q := 24115150849) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_18 (q := 430440972289) (p := 6149156747) (s := 430440972289) (r := 7)
      [6149156747] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3891) (q := 430440972289) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_18 (q := 61703454721) (p := 61703454721) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3923) (q := 61703454721) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_18 (q := 254273912833) (p := 197) (r := 3)
      [197] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3943) (q := 254273912833) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_18 (q := 87045439489) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3953) (q := 87045439489) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_18 (q := 10399252481) (p := 10399252481) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 3967) (q := 10399252481) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_18 (q := 101141446657) (p := 307) (s := 101141446657) (r := 7)
      [510233, 307] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4019) (q := 101141446657) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_18 (q := 550230294529) (p := 233) (r := 3)
      [233] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4021) (q := 550230294529) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_18 (q := 382111580161) (p := 499) (r := 5)
      [1993, 997, 499] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4049) (q := 382111580161) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_18 (q := 25625100289) (p := 5) (s := 8186933) (r := 3)
      [5] [8186933] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4073) (q := 25625100289) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_18 (q := 188194226177) (p := 167) (s := 188194226177) (r := 3)
      [167] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4079) (q := 188194226177) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_18 (q := 6428295169) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4087) (q := 6428295169) (by decide +kernel)

private def vertices_19 : List ℕ := [3, 5, 7, 11, 17, 71, 101, 239, 283, 62549, 359549, 3586777, 4314587, 553374709, 1182742661, 20162543617, 21772408597, 25035276289, 57317785601, 66988277761, 68701126657, 102927695873, 127165530113, 182142369793, 467069304833, 732006187009, 2656233848833, 3413906030593]
private theorem ordinary_19 : ∀ p ∈ vertices_19, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_19, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 101), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 239), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 283), by decide, by decide⟩
  · exact ⟨prime_62549, by decide, by decide⟩
  · exact ⟨prime_359549, by decide, by decide⟩
  · exact ⟨prime_3586777, by decide, by decide⟩
  · exact ⟨prime_4314587, by decide, by decide⟩
  · exact ⟨prime_553374709, by decide, by decide⟩
  · exact ⟨prime_1182742661, by decide, by decide⟩
  · exact ⟨prime_20162543617, by decide, by decide⟩
  · exact ⟨prime_21772408597, by decide, by decide⟩
  · exact ⟨prime_25035276289, by decide, by decide⟩
  · exact ⟨prime_57317785601, by decide, by decide⟩
  · exact ⟨prime_66988277761, by decide, by decide⟩
  · exact ⟨prime_68701126657, by decide, by decide⟩
  · exact ⟨prime_102927695873, by decide, by decide⟩
  · exact ⟨prime_127165530113, by decide, by decide⟩
  · exact ⟨prime_182142369793, by decide, by decide⟩
  · exact ⟨prime_467069304833, by decide, by decide⟩
  · exact ⟨prime_732006187009, by decide, by decide⟩
  · exact ⟨prime_2656233848833, by decide, by decide⟩
  · exact ⟨prime_3413906030593, by decide, by decide⟩

private def divisors_19 : List ℕ := [4099, 4111, 4143, 4177, 4227, 4231, 4259, 4273, 4283, 4289, 4341, 4373]
set_option maxHeartbeats 1200000 in
private theorem exclusions_19 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_19, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_19, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_19 (q := 2656233848833) (p := 71) (r := 3)
      [21772408597, 283, 71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4099) (q := 2656233848833) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_19 (q := 127165530113) (p := 127165530113) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4111) (q := 127165530113) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_19 (q := 732006187009) (p := 17) (r := 3)
      [101, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4143) (q := 732006187009) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_19 (q := 102927695873) (p := 71) (r := 3)
      [553374709, 71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4177) (q := 102927695873) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_19 (q := 68701126657) (p := 71) (r := 3)
      [3586777, 71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4227) (q := 68701126657) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_19 (q := 3413906030593) (p := 62549) (r := 3)
      [62549] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4231) (q := 3413906030593) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_19 (q := 66988277761) (p := 359549) (r := 3)
      [4314587, 359549] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4259) (q := 66988277761) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_19 (q := 20162543617) (p := 20162543617) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4273) (q := 20162543617) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_19 (q := 467069304833) (p := 467069304833) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4283) (q := 467069304833) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_19 (q := 182142369793) (p := 11) (s := 1182742661) (r := 3)
      [11] [1182742661] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4289) (q := 182142369793) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_19 (q := 25035276289) (p := 239) (s := 25035276289) (r := 5)
      [239] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4341) (q := 25035276289) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_19 (q := 57317785601) (p := 11) (s := 57317785601) (r := 3)
      [11] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4373) (q := 57317785601) (by decide +kernel)

private def vertices_20 : List ℕ := [3, 5, 13, 23, 337, 4231, 229799, 1832681, 140232263, 2349334529, 2368208897, 4637851649, 4845469697, 7239892993, 51408535553, 54348218369, 153200099329, 160988397569, 248772034561, 541744168961, 681595371521]
private theorem ordinary_20 : ∀ p ∈ vertices_20, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_20, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 337), by decide, by decide⟩
  · exact ⟨prime_4231, by decide, by decide⟩
  · exact ⟨prime_229799, by decide, by decide⟩
  · exact ⟨prime_1832681, by decide, by decide⟩
  · exact ⟨prime_140232263, by decide, by decide⟩
  · exact ⟨prime_2349334529, by decide, by decide⟩
  · exact ⟨prime_2368208897, by decide, by decide⟩
  · exact ⟨prime_4637851649, by decide, by decide⟩
  · exact ⟨prime_4845469697, by decide, by decide⟩
  · exact ⟨prime_7239892993, by decide, by decide⟩
  · exact ⟨prime_51408535553, by decide, by decide⟩
  · exact ⟨prime_54348218369, by decide, by decide⟩
  · exact ⟨prime_153200099329, by decide, by decide⟩
  · exact ⟨prime_160988397569, by decide, by decide⟩
  · exact ⟨prime_248772034561, by decide, by decide⟩
  · exact ⟨prime_541744168961, by decide, by decide⟩
  · exact ⟨prime_681595371521, by decide, by decide⟩

private def divisors_20 : List ℕ := [4397, 4423, 4457, 4481, 4507, 4517, 4519, 4583, 4603, 4621, 4643, 4713]
set_option maxHeartbeats 1200000 in
private theorem exclusions_20 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_20, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_20, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_20 (q := 541744168961) (p := 1832681) (s := 541744168961) (r := 3)
      [1832681] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4397) (q := 541744168961) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 4637851649) (p := 4637851649) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4423) (q := 4637851649) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 51408535553) (p := 51408535553) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4457) (q := 51408535553) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 2349334529) (p := 2349334529) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4481) (q := 2349334529) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 54348218369) (p := 54348218369) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4507) (q := 54348218369) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 2368208897) (p := 2368208897) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4517) (q := 2368208897) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 248772034561) (p := 4231) (r := 23)
      [140232263, 4231] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4519) (q := 248772034561) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 160988397569) (p := 160988397569) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4583) (q := 160988397569) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 7239892993) (p := 337) (r := 13)
      [337] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4603) (q := 7239892993) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 4845469697) (p := 4845469697) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4621) (q := 4845469697) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 681595371521) (p := 681595371521) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4643) (q := 681595371521) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_20 (q := 153200099329) (p := 229799) (r := 5)
      [229799] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4713) (q := 153200099329) (by decide +kernel)

private def vertices_21 : List ℕ := [3, 5, 11, 17, 43, 67, 16061, 34631, 229247, 178830979, 2123803307, 3584290313, 7570194433, 12742819841, 15102640129, 15379464193, 22455779329, 38086901761, 88455905281, 176911810561, 353823621121, 408609095681, 1275936636929, 2002717769729, 2999171153921]
private theorem ordinary_21 : ∀ p ∈ vertices_21, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices_21, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 43), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 67), by decide, by decide⟩
  · exact ⟨prime_16061, by decide, by decide⟩
  · exact ⟨prime_34631, by decide, by decide⟩
  · exact ⟨prime_229247, by decide, by decide⟩
  · exact ⟨prime_178830979, by decide, by decide⟩
  · exact ⟨prime_2123803307, by decide, by decide⟩
  · exact ⟨prime_3584290313, by decide, by decide⟩
  · exact ⟨prime_7570194433, by decide, by decide⟩
  · exact ⟨prime_12742819841, by decide, by decide⟩
  · exact ⟨prime_15102640129, by decide, by decide⟩
  · exact ⟨prime_15379464193, by decide, by decide⟩
  · exact ⟨prime_22455779329, by decide, by decide⟩
  · exact ⟨prime_38086901761, by decide, by decide⟩
  · exact ⟨prime_88455905281, by decide, by decide⟩
  · exact ⟨prime_176911810561, by decide, by decide⟩
  · exact ⟨prime_353823621121, by decide, by decide⟩
  · exact ⟨prime_408609095681, by decide, by decide⟩
  · exact ⟨prime_1275936636929, by decide, by decide⟩
  · exact ⟨prime_2002717769729, by decide, by decide⟩
  · exact ⟨prime_2999171153921, by decide, by decide⟩

private def divisors_21 : List ℕ := [4759, 4787, 4801, 4813, 4817, 4843, 4861, 4871, 4889, 4987, 4999]
set_option maxHeartbeats 1200000 in
private theorem exclusions_21 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ divisors_21, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  simp only [divisors_21, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Unitary53OddPaths.square_path h uniq ordinary_21 (q := 22455779329) (p := 34631) (r := 3)
      [34631] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4759) (q := 22455779329) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_21 (q := 2999171153921) (p := 17) (r := 3)
      [67, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4787) (q := 2999171153921) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_21 (q := 15102640129) (p := 5) (s := 16061) (r := 3)
      [5] [16061] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4801) (q := 15102640129) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_21 (q := 7570194433) (p := 229247) (r := 3)
      [229247] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4813) (q := 7570194433) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_21 (q := 2002717769729) (p := 5) (s := 2002717769729) (r := 3)
      [5] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4817) (q := 2002717769729) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_21 (q := 38086901761) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4843) (q := 38086901761) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_21 (q := 12742819841) (p := 2123803307) (s := 12742819841) (r := 3)
      [2123803307] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4861) (q := 12742819841) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_21 (q := 408609095681) (p := 3584290313) (r := 11)
      [3584290313] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4871) (q := 408609095681) (by decide +kernel)
  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_21 (q := 15379464193) (p := 178830979) (s := 15379464193) (r := 43)
      [178830979] [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4889) (q := 15379464193) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_21 (q := 1275936636929) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4987) (q := 1275936636929) (by decide +kernel)
  · apply Unitary53OddPaths.square_path h uniq ordinary_21 (q := 353823621121) (p := 17) (r := 3)
      [176911810561, 88455905281, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact ExtendedSeed53.seed_dvd (d := 4999) (q := 353823621121) (by decide +kernel)

/-- All admissible exponents at level eighteen avoid the odd multiples listed in the table. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ forbidden, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d hd
  have map : forbidden = divisors_0 ++ divisors_1 ++ divisors_2 ++ divisors_3 ++ divisors_4 ++ divisors_5 ++ divisors_6 ++ divisors_7 ++ divisors_8 ++ divisors_9 ++ divisors_10 ++ divisors_11 ++ divisors_12 ++ divisors_13 ++ divisors_14 ++ divisors_15 ++ divisors_16 ++ divisors_17 ++ divisors_18 ++ divisors_19 ++ divisors_20 ++ divisors_21 := by decide +kernel
  rw [map] at hd
  simp only [List.mem_append] at hd
  rcases hd with hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd
  · exact exclusions_0 h uniq d hd
  · exact exclusions_1 h uniq d hd
  · exact exclusions_2 h uniq d hd
  · exact exclusions_3 h uniq d hd
  · exact exclusions_4 h uniq d hd
  · exact exclusions_5 h uniq d hd
  · exact exclusions_6 h uniq d hd
  · exact exclusions_7 h uniq d hd
  · exact exclusions_8 h uniq d hd
  · exact exclusions_9 h uniq d hd
  · exact exclusions_10 h uniq d hd
  · exact exclusions_11 h uniq d hd
  · exact exclusions_12 h uniq d hd
  · exact exclusions_13 h uniq d hd
  · exact exclusions_14 h uniq d hd
  · exact exclusions_15 h uniq d hd
  · exact exclusions_16 h uniq d hd
  · exact exclusions_17 h uniq d hd
  · exact exclusions_18 h uniq d hd
  · exact exclusions_19 h uniq d hd
  · exact exclusions_20 h uniq d hd
  · exact exclusions_21 h uniq d hd

end Extended53
