import MixedComposite

namespace MixedResidual

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem prime_223 : Nat.Prime 223 :=
  prime_of_lucas 223 3 3 [(2, 1), (3, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

theorem prime_229 : Nat.Prime 229 :=
  prime_of_lucas 229 6 3 [(2, 2), (3, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

theorem prime_233 : Nat.Prime 233 :=
  prime_of_lucas 233 3 3 [(2, 3), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

theorem prime_239 : Nat.Prime 239 :=
  prime_of_lucas 239 7 3 [(2, 1), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

theorem prime_241 : Nat.Prime 241 :=
  prime_of_lucas 241 7 3 [(2, 4), (3, 1), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

theorem prime_251 : Nat.Prime 251 :=
  prime_of_lucas 251 6 3 [(2, 1), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

theorem prime_281 : Nat.Prime 281 :=
  prime_of_lucas 281 3 3 [(2, 3), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

theorem prime_283 : Nat.Prime 283 :=
  prime_of_lucas 283 3 3 [(2, 1), (3, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

theorem prime_293 : Nat.Prime 293 :=
  prime_of_lucas 293 2 3 [(2, 2), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

theorem prime_311 : Nat.Prime 311 :=
  prime_of_lucas 311 17 3 [(2, 1), (5, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

theorem prime_331 : Nat.Prime 331 :=
  prime_of_lucas 331 3 3 [(2, 1), (3, 1), (5, 1), (11, 1)]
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

theorem prime_359 : Nat.Prime 359 :=
  prime_of_lucas 359 7 3 [(2, 1), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 179))
    (by decide +kernel) (by decide +kernel)

theorem prime_367 : Nat.Prime 367 :=
  prime_of_lucas 367 6 3 [(2, 1), (3, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

theorem prime_379 : Nat.Prime 379 :=
  prime_of_lucas 379 2 3 [(2, 1), (3, 3), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

theorem prime_409 : Nat.Prime 409 :=
  prime_of_lucas 409 21 3 [(2, 3), (3, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

theorem prime_433 : Nat.Prime 433 :=
  prime_of_lucas 433 5 3 [(2, 4), (3, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

theorem prime_439 : Nat.Prime 439 :=
  prime_of_lucas 439 15 3 [(2, 1), (3, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

theorem prime_443 : Nat.Prime 443 :=
  prime_of_lucas 443 2 3 [(2, 1), (13, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

theorem prime_479 : Nat.Prime 479 :=
  prime_of_lucas 479 13 3 [(2, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_239)
    (by decide +kernel) (by decide +kernel)

theorem prime_499 : Nat.Prime 499 :=
  prime_of_lucas 499 7 3 [(2, 1), (3, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

theorem prime_503 : Nat.Prime 503 :=
  prime_of_lucas 503 5 3 [(2, 1), (251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_251)
    (by decide +kernel) (by decide +kernel)

theorem prime_509 : Nat.Prime 509 :=
  prime_of_lucas 509 2 3 [(2, 2), (127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 127))
    (by decide +kernel) (by decide +kernel)

theorem prime_521 : Nat.Prime 521 :=
  prime_of_lucas 521 3 3 [(2, 3), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

theorem prime_607 : Nat.Prime 607 :=
  prime_of_lucas 607 3 3 [(2, 1), (3, 1), (101, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 101))
    (by decide +kernel) (by decide +kernel)

theorem prime_641 : Nat.Prime 641 :=
  prime_of_lucas 641 3 3 [(2, 7), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

theorem prime_709 : Nat.Prime 709 :=
  prime_of_lucas 709 2 3 [(2, 2), (3, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

theorem prime_719 : Nat.Prime 719 :=
  prime_of_lucas 719 11 3 [(2, 1), (359, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_359)
    (by decide +kernel) (by decide +kernel)

theorem prime_829 : Nat.Prime 829 :=
  prime_of_lucas 829 2 3 [(2, 2), (3, 2), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

theorem prime_953 : Nat.Prime 953 :=
  prime_of_lucas 953 3 3 [(2, 3), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

theorem prime_1013 : Nat.Prime 1013 :=
  prime_of_lucas 1013 3 3 [(2, 2), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

theorem prime_1097 : Nat.Prime 1097 :=
  prime_of_lucas 1097 3 3 [(2, 3), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

theorem prime_1171 : Nat.Prime 1171 :=
  prime_of_lucas 1171 2 3 [(2, 1), (3, 2), (5, 1), (13, 1)]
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

theorem prime_1231 : Nat.Prime 1231 :=
  prime_of_lucas 1231 3 3 [(2, 1), (3, 1), (5, 1), (41, 1)]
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

theorem prime_1283 : Nat.Prime 1283 :=
  prime_of_lucas 1283 2 3 [(2, 1), (641, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_641)
    (by decide +kernel) (by decide +kernel)

theorem prime_1289 : Nat.Prime 1289 :=
  prime_of_lucas 1289 6 3 [(2, 3), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

theorem prime_1297 : Nat.Prime 1297 :=
  prime_of_lucas 1297 10 3 [(2, 4), (3, 4)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

theorem prime_1423 : Nat.Prime 1423 :=
  prime_of_lucas 1423 3 3 [(2, 1), (3, 2), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

theorem prime_1459 : Nat.Prime 1459 :=
  prime_of_lucas 1459 3 3 [(2, 1), (3, 6)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

theorem prime_1483 : Nat.Prime 1483 :=
  prime_of_lucas 1483 2 3 [(2, 1), (3, 1), (13, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

theorem prime_1567 : Nat.Prime 1567 :=
  prime_of_lucas 1567 3 3 [(2, 1), (3, 3), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

theorem prime_1723 : Nat.Prime 1723 :=
  prime_of_lucas 1723 3 3 [(2, 1), (3, 1), (7, 1), (41, 1)]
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

theorem prime_1759 : Nat.Prime 1759 :=
  prime_of_lucas 1759 6 3 [(2, 1), (3, 1), (293, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_293)
    (by decide +kernel) (by decide +kernel)

theorem prime_1867 : Nat.Prime 1867 :=
  prime_of_lucas 1867 2 3 [(2, 1), (3, 1), (311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_311)
    (by decide +kernel) (by decide +kernel)

theorem prime_1901 : Nat.Prime 1901 :=
  prime_of_lucas 1901 2 3 [(2, 2), (5, 2), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

theorem prime_1907 : Nat.Prime 1907 :=
  prime_of_lucas 1907 2 3 [(2, 1), (953, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_953)
    (by decide +kernel) (by decide +kernel)

theorem prime_1931 : Nat.Prime 1931 :=
  prime_of_lucas 1931 2 3 [(2, 1), (5, 1), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 193))
    (by decide +kernel) (by decide +kernel)

theorem prime_1973 : Nat.Prime 1973 :=
  prime_of_lucas 1973 2 3 [(2, 2), (17, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

theorem prime_1979 : Nat.Prime 1979 :=
  prime_of_lucas 1979 2 3 [(2, 1), (23, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

theorem prime_1987 : Nat.Prime 1987 :=
  prime_of_lucas 1987 2 3 [(2, 1), (3, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_331)
    (by decide +kernel) (by decide +kernel)

theorem prime_1997 : Nat.Prime 1997 :=
  prime_of_lucas 1997 2 3 [(2, 2), (499, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_499)
    (by decide +kernel) (by decide +kernel)

theorem prime_2011 : Nat.Prime 2011 :=
  prime_of_lucas 2011 3 3 [(2, 1), (3, 1), (5, 1), (67, 1)]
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

theorem prime_2203 : Nat.Prime 2203 :=
  prime_of_lucas 2203 5 4 [(2, 1), (3, 1), (367, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_367)
    (by decide +kernel) (by decide +kernel)

theorem prime_2251 : Nat.Prime 2251 :=
  prime_of_lucas 2251 7 4 [(2, 1), (3, 2), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

theorem prime_2267 : Nat.Prime 2267 :=
  prime_of_lucas 2267 2 4 [(2, 1), (11, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

theorem prime_2393 : Nat.Prime 2393 :=
  prime_of_lucas 2393 3 4 [(2, 3), (13, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

theorem prime_2579 : Nat.Prime 2579 :=
  prime_of_lucas 2579 2 4 [(2, 1), (1289, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1289)
    (by decide +kernel) (by decide +kernel)

theorem prime_2659 : Nat.Prime 2659 :=
  prime_of_lucas 2659 2 4 [(2, 1), (3, 1), (443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_443)
    (by decide +kernel) (by decide +kernel)

theorem prime_2707 : Nat.Prime 2707 :=
  prime_of_lucas 2707 2 4 [(2, 1), (3, 1), (11, 1), (41, 1)]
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

theorem prime_2837 : Nat.Prime 2837 :=
  prime_of_lucas 2837 2 4 [(2, 2), (709, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_709)
    (by decide +kernel) (by decide +kernel)

theorem prime_2887 : Nat.Prime 2887 :=
  prime_of_lucas 2887 5 4 [(2, 1), (3, 1), (13, 1), (37, 1)]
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

theorem prime_3037 : Nat.Prime 3037 :=
  prime_of_lucas 3037 2 4 [(2, 2), (3, 1), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

theorem prime_3083 : Nat.Prime 3083 :=
  prime_of_lucas 3083 2 4 [(2, 1), (23, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

theorem prime_3251 : Nat.Prime 3251 :=
  prime_of_lucas 3251 6 4 [(2, 1), (5, 3), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

theorem prime_3347 : Nat.Prime 3347 :=
  prime_of_lucas 3347 2 4 [(2, 1), (7, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_239)
    (by decide +kernel) (by decide +kernel)

theorem prime_3643 : Nat.Prime 3643 :=
  prime_of_lucas 3643 2 4 [(2, 1), (3, 1), (607, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_607)
    (by decide +kernel) (by decide +kernel)

theorem prime_3691 : Nat.Prime 3691 :=
  prime_of_lucas 3691 2 4 [(2, 1), (3, 2), (5, 1), (41, 1)]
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

theorem prime_3761 : Nat.Prime 3761 :=
  prime_of_lucas 3761 3 4 [(2, 4), (5, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

theorem prime_3803 : Nat.Prime 3803 :=
  prime_of_lucas 3803 2 4 [(2, 1), (1901, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1901)
    (by decide +kernel) (by decide +kernel)

theorem prime_3947 : Nat.Prime 3947 :=
  prime_of_lucas 3947 2 4 [(2, 1), (1973, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1973)
    (by decide +kernel) (by decide +kernel)

theorem prime_4003 : Nat.Prime 4003 :=
  prime_of_lucas 4003 2 4 [(2, 1), (3, 1), (23, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

theorem prime_4019 : Nat.Prime 4019 :=
  prime_of_lucas 4019 2 4 [(2, 1), (7, 2), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

theorem prime_4091 : Nat.Prime 4091 :=
  prime_of_lucas 4091 2 4 [(2, 1), (5, 1), (409, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_409)
    (by decide +kernel) (by decide +kernel)

theorem prime_4549 : Nat.Prime 4549 :=
  prime_of_lucas 4549 6 4 [(2, 2), (3, 1), (379, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_379)
    (by decide +kernel) (by decide +kernel)

theorem prime_4889 : Nat.Prime 4889 :=
  prime_of_lucas 4889 3 4 [(2, 3), (13, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

theorem prime_5153 : Nat.Prime 5153 :=
  prime_of_lucas 5153 5 4 [(2, 5), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

theorem prime_6079 : Nat.Prime 6079 :=
  prime_of_lucas 6079 17 4 [(2, 1), (3, 1), (1013, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1013)
    (by decide +kernel) (by decide +kernel)

theorem prime_7607 : Nat.Prime 7607 :=
  prime_of_lucas 7607 5 4 [(2, 1), (3803, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3803)
    (by decide +kernel) (by decide +kernel)

theorem prime_8623 : Nat.Prime 8623 :=
  prime_of_lucas 8623 3 4 [(2, 1), (3, 2), (479, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_479)
    (by decide +kernel) (by decide +kernel)

theorem prime_9283 : Nat.Prime 9283 :=
  prime_of_lucas 9283 2 4 [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

theorem prime_10067 : Nat.Prime 10067 :=
  prime_of_lucas 10067 2 4 [(2, 1), (7, 1), (719, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_719)
    (by decide +kernel) (by decide +kernel)

theorem prime_13219 : Nat.Prime 13219 :=
  prime_of_lucas 13219 3 4 [(2, 1), (3, 1), (2203, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2203)
    (by decide +kernel) (by decide +kernel)

theorem prime_15271 : Nat.Prime 15271 :=
  prime_of_lucas 15271 11 4 [(2, 1), (3, 1), (5, 1), (509, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_509)
    (by decide +kernel) (by decide +kernel)

theorem prime_15671 : Nat.Prime 15671 :=
  prime_of_lucas 15671 13 4 [(2, 1), (5, 1), (1567, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_1567)
    (by decide +kernel) (by decide +kernel)

theorem prime_18913 : Nat.Prime 18913 :=
  prime_of_lucas 18913 7 4 [(2, 5), (3, 1), (197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 197))
    (by decide +kernel) (by decide +kernel)

theorem prime_21859 : Nat.Prime 21859 :=
  prime_of_lucas 21859 2 4 [(2, 1), (3, 1), (3643, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3643)
    (by decide +kernel) (by decide +kernel)

theorem prime_22147 : Nat.Prime 22147 :=
  prime_of_lucas 22147 5 4 [(2, 1), (3, 1), (3691, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3691)
    (by decide +kernel) (by decide +kernel)

theorem prime_24133 : Nat.Prime 24133 :=
  prime_of_lucas 24133 6 4 [(2, 2), (3, 1), (2011, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2011)
    (by decide +kernel) (by decide +kernel)

theorem prime_26437 : Nat.Prime 26437 :=
  prime_of_lucas 26437 5 4 [(2, 2), (3, 1), (2203, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2203)
    (by decide +kernel) (by decide +kernel)

theorem prime_28579 : Nat.Prime 28579 :=
  prime_of_lucas 28579 2 4 [(2, 1), (3, 1), (11, 1), (433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_433)
    (by decide +kernel) (by decide +kernel)

theorem prime_30389 : Nat.Prime 30389 :=
  prime_of_lucas 30389 2 4 [(2, 2), (71, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

theorem prime_30949 : Nat.Prime 30949 :=
  prime_of_lucas 30949 10 4 [(2, 2), (3, 1), (2579, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2579)
    (by decide +kernel) (by decide +kernel)

theorem prime_35141 : Nat.Prime 35141 :=
  prime_of_lucas 35141 2 5 [(2, 2), (5, 1), (7, 1), (251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_251)
    (by decide +kernel) (by decide +kernel)

theorem prime_43717 : Nat.Prime 43717 :=
  prime_of_lucas 43717 5 5 [(2, 2), (3, 1), (3643, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3643)
    (by decide +kernel) (by decide +kernel)

theorem prime_44809 : Nat.Prime 44809 :=
  prime_of_lucas 44809 11 5 [(2, 3), (3, 1), (1867, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1867)
    (by decide +kernel) (by decide +kernel)

theorem prime_86171 : Nat.Prime 86171 :=
  prime_of_lucas 86171 7 5 [(2, 1), (5, 1), (7, 1), (1231, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_1231)
    (by decide +kernel) (by decide +kernel)

theorem prime_122921 : Nat.Prime 122921 :=
  prime_of_lucas 122921 3 5 [(2, 3), (5, 1), (7, 1), (439, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_439)
    (by decide +kernel) (by decide +kernel)

theorem prime_311533 : Nat.Prime 311533 :=
  prime_of_lucas 311533 23 5 [(2, 2), (3, 1), (13, 1), (1997, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1997)
    (by decide +kernel) (by decide +kernel)

theorem prime_321313 : Nat.Prime 321313 :=
  prime_of_lucas 321313 7 5 [(2, 5), (3, 1), (3347, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3347)
    (by decide +kernel) (by decide +kernel)

theorem prime_364669 : Nat.Prime 364669 :=
  prime_of_lucas 364669 2 5 [(2, 2), (3, 1), (30389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_30389)
    (by decide +kernel) (by decide +kernel)

theorem prime_365089 : Nat.Prime 365089 :=
  prime_of_lucas 365089 23 5 [(2, 5), (3, 1), (3803, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3803)
    (by decide +kernel) (by decide +kernel)

theorem prime_503351 : Nat.Prime 503351 :=
  prime_of_lucas 503351 7 5 [(2, 1), (5, 2), (10067, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_10067)
    (by decide +kernel) (by decide +kernel)

theorem prime_624469 : Nat.Prime 624469 :=
  prime_of_lucas 624469 11 6 [(2, 2), (3, 1), (13, 1), (4003, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_4003)
    (by decide +kernel) (by decide +kernel)

theorem prime_773147 : Nat.Prime 773147 :=
  prime_of_lucas 773147 2 6 [(2, 1), (11, 1), (113, 1), (311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 113)
      · exact prime_311)
    (by decide +kernel) (by decide +kernel)

theorem prime_837373 : Nat.Prime 837373 :=
  prime_of_lucas 837373 5 6 [(2, 2), (3, 1), (31, 1), (2251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_2251)
    (by decide +kernel) (by decide +kernel)

theorem prime_903919 : Nat.Prime 903919 :=
  prime_of_lucas 903919 6 6 [(2, 1), (3, 1), (79, 1), (1907, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79)
      · exact prime_1907)
    (by decide +kernel) (by decide +kernel)

theorem prime_1018763 : Nat.Prime 1018763 :=
  prime_of_lucas 1018763 2 6 [(2, 1), (23, 1), (22147, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_22147)
    (by decide +kernel) (by decide +kernel)

theorem prime_1681003 : Nat.Prime 1681003 :=
  prime_of_lucas 1681003 11 6 [(2, 1), (3, 2), (47, 1), (1987, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_1987)
    (by decide +kernel) (by decide +kernel)

theorem prime_1807837 : Nat.Prime 1807837 :=
  prime_of_lucas 1807837 7 6 [(2, 2), (3, 1), (79, 1), (1907, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79)
      · exact prime_1907)
    (by decide +kernel) (by decide +kernel)

theorem prime_2023843 : Nat.Prime 2023843 :=
  prime_of_lucas 2023843 2 6 [(2, 1), (3, 1), (19, 1), (41, 1), (433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_433)
    (by decide +kernel) (by decide +kernel)

theorem prime_2108461 : Nat.Prime 2108461 :=
  prime_of_lucas 2108461 2 6 [(2, 2), (3, 1), (5, 1), (35141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_35141)
    (by decide +kernel) (by decide +kernel)

theorem prime_7416361 : Nat.Prime 7416361 :=
  prime_of_lucas 7416361 11 6 [(2, 3), (3, 5), (5, 1), (7, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

theorem prime_8550469 : Nat.Prime 8550469 :=
  prime_of_lucas 8550469 10 7 [(2, 2), (3, 3), (41, 1), (1931, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_1931)
    (by decide +kernel) (by decide +kernel)

theorem prime_13035571 : Nat.Prime 13035571 :=
  prime_of_lucas 13035571 3 7 [(2, 1), (3, 1), (5, 1), (293, 1), (1483, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_293
      · exact prime_1483)
    (by decide +kernel) (by decide +kernel)

theorem prime_13152673 : Nat.Prime 13152673 :=
  prime_of_lucas 13152673 5 7 [(2, 5), (3, 3), (13, 1), (1171, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1171)
    (by decide +kernel) (by decide +kernel)

theorem prime_21084611 : Nat.Prime 21084611 :=
  prime_of_lucas 21084611 6 7 [(2, 1), (5, 1), (2108461, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_2108461)
    (by decide +kernel) (by decide +kernel)

theorem prime_26071141 : Nat.Prime 26071141 :=
  prime_of_lucas 26071141 7 7 [(2, 2), (3, 1), (5, 1), (293, 1), (1483, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_293
      · exact prime_1483)
    (by decide +kernel) (by decide +kernel)

theorem prime_32842549 : Nat.Prime 32842549 :=
  prime_of_lucas 32842549 6 7 [(2, 2), (3, 2), (223, 1), (4091, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_223
      · exact prime_4091)
    (by decide +kernel) (by decide +kernel)

theorem prime_35564761 : Nat.Prime 35564761 :=
  prime_of_lucas 35564761 19 7 [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (1283, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1283)
    (by decide +kernel) (by decide +kernel)

theorem prime_47392381 : Nat.Prime 47392381 :=
  prime_of_lucas 47392381 6 7 [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1), (1297, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_1297)
    (by decide +kernel) (by decide +kernel)

theorem prime_62629153 : Nat.Prime 62629153 :=
  prime_of_lucas 62629153 5 7 [(2, 5), (3, 1), (241, 1), (2707, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_241
      · exact prime_2707)
    (by decide +kernel) (by decide +kernel)

theorem prime_120005989 : Nat.Prime 120005989 :=
  prime_of_lucas 120005989 6 7 [(2, 2), (3, 1), (2659, 1), (3761, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2659
      · exact prime_3761)
    (by decide +kernel) (by decide +kernel)

theorem prime_170368309 : Nat.Prime 170368309 :=
  prime_of_lucas 170368309 10 8 [(2, 2), (3, 2), (11, 1), (109, 1), (3947, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 109)
      · exact prime_3947)
    (by decide +kernel) (by decide +kernel)

theorem prime_1121268487 : Nat.Prime 1121268487 :=
  prime_of_lucas 1121268487 3 8 [(2, 1), (3, 1), (13, 1), (503, 1), (28579, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_503
      · exact prime_28579)
    (by decide +kernel) (by decide +kernel)

theorem prime_2932504769 : Nat.Prime 2932504769 :=
  prime_of_lucas 2932504769 3 9 [(2, 6), (31, 1), (521, 1), (2837, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_521
      · exact prime_2837)
    (by decide +kernel) (by decide +kernel)

theorem prime_9152676139 : Nat.Prime 9152676139 :=
  prime_of_lucas 9152676139 2 9 [(2, 1), (3, 1), (17, 1), (29, 1), (509, 1), (6079, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_509
      · exact prime_6079)
    (by decide +kernel) (by decide +kernel)

theorem prime_9785207941 : Nat.Prime 9785207941 :=
  prime_of_lucas 9785207941 7 9 [(2, 2), (3, 1), (5, 1), (8623, 1), (18913, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_8623
      · exact prime_18913)
    (by decide +kernel) (by decide +kernel)

theorem prime_28136152951 : Nat.Prime 28136152951 :=
  prime_of_lucas 28136152951 3 9 [(2, 1), (3, 1), (5, 2), (89, 1), (409, 1), (5153, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 89)
      · exact prime_409
      · exact prime_5153)
    (by decide +kernel) (by decide +kernel)

theorem prime_35273039401 : Nat.Prime 35273039401 :=
  prime_of_lucas 35273039401 7 10 [(2, 3), (3, 2), (5, 2), (47, 1), (293, 1), (1423, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_293
      · exact prime_1423)
    (by decide +kernel) (by decide +kernel)

theorem prime_111349165273 : Nat.Prime 111349165273 :=
  prime_of_lucas 111349165273 5 10 [(2, 3), (3, 1), (47, 1), (61, 1), (331, 1), (4889, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 61)
      · exact prime_331
      · exact prime_4889)
    (by decide +kernel) (by decide +kernel)

theorem prime_136992911173 : Nat.Prime 136992911173 :=
  prime_of_lucas 136992911173 6 10 [(2, 2), (3, 1), (13, 1), (67, 1), (1723, 1), (7607, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_1723
      · exact prime_7607)
    (by decide +kernel) (by decide +kernel)

theorem prime_165768537521 : Nat.Prime 165768537521 :=
  prime_of_lucas 165768537521 3 10 [(2, 4), (5, 1), (47, 1), (2887, 1), (15271, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_2887
      · exact prime_15271)
    (by decide +kernel) (by decide +kernel)

theorem prime_334305543667 : Nat.Prime 334305543667 :=
  prime_of_lucas 334305543667 2 10 [(2, 1), (3, 1), (19, 1), (2932504769, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_2932504769)
    (by decide +kernel) (by decide +kernel)

theorem prime_366107045561 : Nat.Prime 366107045561 :=
  prime_of_lucas 366107045561 3 10 [(2, 3), (5, 1), (9152676139, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_9152676139)
    (by decide +kernel) (by decide +kernel)

theorem prime_773339215189 : Nat.Prime 773339215189 :=
  prime_of_lucas 773339215189 6 11 [(2, 2), (3, 1), (443, 1), (9283, 1), (15671, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_443
      · exact prime_9283
      · exact prime_15671)
    (by decide +kernel) (by decide +kernel)

theorem prime_1006649106109 : Nat.Prime 1006649106109 :=
  prime_of_lucas 1006649106109 6 11 [(2, 2), (3, 1), (67, 1), (4019, 1), (311533, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_4019
      · exact prime_311533)
    (by decide +kernel) (by decide +kernel)

theorem prime_4680277611337 : Nat.Prime 4680277611337 :=
  prime_of_lucas 4680277611337 5 11 [(2, 3), (3, 2), (3083, 1), (21084611, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3083
      · exact prime_21084611)
    (by decide +kernel) (by decide +kernel)

theorem prime_6415042872829 : Nat.Prime 6415042872829 :=
  prime_of_lucas 6415042872829 2 11 [(2, 2), (3, 1), (19, 1), (28136152951, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_28136152951)
    (by decide +kernel) (by decide +kernel)

theorem prime_479600229684911 : Nat.Prime 479600229684911 :=
  prime_of_lucas 479600229684911 11 13 [(2, 1), (5, 1), (131, 1), (366107045561, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 131)
      · exact prime_366107045561)
    (by decide +kernel) (by decide +kernel)

theorem prime_6312498223112798581 : Nat.Prime 6312498223112798581 :=
  prime_of_lucas 6312498223112798581 6 16 [(2, 2), (3, 2), (5, 1), (73, 1), (233, 1), (1018763, 1), (2023843, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 73)
      · exact prime_233
      · exact prime_1018763
      · exact prime_2023843)
    (by decide +kernel) (by decide +kernel)

theorem prime_7364581260298265011 : Nat.Prime 7364581260298265011 :=
  prime_of_lucas 7364581260298265011 2 16 [(2, 1), (3, 1), (5, 1), (7, 1), (73, 1), (233, 1), (1018763, 1), (2023843, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact prime_233
      · exact prime_1018763
      · exact prime_2023843)
    (by decide +kernel) (by decide +kernel)

theorem prime_88374975123579180133 : Nat.Prime 88374975123579180133 :=
  prime_of_lucas 88374975123579180133 2 17 [(2, 2), (3, 1), (7364581260298265011, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_7364581260298265011)
    (by decide +kernel) (by decide +kernel)

theorem prime_252587078442657646537 : Nat.Prime 252587078442657646537 :=
  prime_of_lucas 252587078442657646537 7 18 [(2, 3), (3, 1), (829, 1), (1979, 1), (6415042872829, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_829
      · exact prime_1979
      · exact prime_6415042872829)
    (by decide +kernel) (by decide +kernel)

theorem prime_22447243681389111753781 : Nat.Prime 22447243681389111753781 :=
  prime_of_lucas 22447243681389111753781 10 19 [(2, 2), (3, 1), (5, 1), (229, 1), (311, 1), (1459, 1), (3037, 1), (3251, 1), (364669, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_229
      · exact prime_311
      · exact prime_1459
      · exact prime_3037
      · exact prime_3251
      · exact prime_364669)
    (by decide +kernel) (by decide +kernel)

theorem prime_434417855820434767471513 : Nat.Prime 434417855820434767471513 :=
  prime_of_lucas 434417855820434767471513 5 20 [(2, 3), (3, 1), (7, 1), (43, 1), (47, 1), (2267, 1), (503351, 1), (1121268487, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_2267
      · exact prime_503351
      · exact prime_1121268487)
    (by decide +kernel) (by decide +kernel)

theorem prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 :=
  prime_of_lucas 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 7 71 [(2, 2), (3, 3), (5, 1), (11, 1), (29, 1), (31, 1), (41, 1), (43, 1), (71, 1), (113, 1), (127, 1), (281, 1), (283, 1), (86171, 1), (122921, 1), (1681003, 1), (7416361, 1), (47392381, 1), (35273039401, 1), (111349165273, 1), (165768537521, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 113)
      · exact (by norm_num : Nat.Prime 127)
      · exact prime_281
      · exact prime_283
      · exact prime_86171
      · exact prime_122921
      · exact prime_1681003
      · exact prime_7416361
      · exact prime_47392381
      · exact prime_35273039401
      · exact prime_111349165273
      · exact prime_165768537521)
    (by decide +kernel) (by decide +kernel)

end MixedResidual
