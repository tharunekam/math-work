import UnitarySecondaryOddPaths

/-! Pure dyadic obstructions for the second exponent. -/
namespace UnitarySecondaryPureLevels

open UnitarySecondaryOddPaths

private theorem prime_35671 : Nat.Prime 35671 :=
  Repeated53Levels.prime_of_lucas 35671 3 4 [(2, 1), (3, 1), (5, 1), (29, 1), (41, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_191827 : Nat.Prime 191827 :=
  Repeated53Levels.prime_of_lucas 191827 2 5 [(2, 1), (3, 2), (10657, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 10657))
    (by decide +kernel) (by decide +kernel)

private theorem prime_25049627 : Nat.Prime 25049627 :=
  Repeated53Levels.prime_of_lucas 25049627 2 7 [(2, 1), (7, 1), (379, 1), (4721, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 379)
      · exact (by norm_num : Nat.Prime 4721))
    (by decide +kernel) (by decide +kernel)

private theorem prime_291271 : Nat.Prime 291271 :=
  Repeated53Levels.prime_of_lucas 291271 15 5 [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3495253 : Nat.Prime 3495253 :=
  Repeated53Levels.prime_of_lucas 3495253 2 6 [(2, 2), (3, 1), (291271, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_291271)
    (by decide +kernel) (by decide +kernel)

private theorem prime_13981013 : Nat.Prime 13981013 :=
  Repeated53Levels.prime_of_lucas 13981013 2 6 [(2, 2), (3495253, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3495253)
    (by decide +kernel) (by decide +kernel)

private theorem prime_27962027 : Nat.Prime 27962027 :=
  Repeated53Levels.prime_of_lucas 27962027 2 7 [(2, 1), (13981013, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_13981013)
    (by decide +kernel) (by decide +kernel)

private theorem prime_167772161 : Nat.Prime 167772161 :=
  Repeated53Levels.prime_of_lucas 167772161 3 7 [(2, 25), (5, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2088763393 : Nat.Prime 2088763393 :=
  Repeated53Levels.prime_of_lucas 2088763393 5 8 [(2, 23), (3, 1), (83, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

private theorem prime_10691018753 : Nat.Prime 10691018753 :=
  Repeated53Levels.prime_of_lucas 10691018753 3 9 [(2, 18), (17, 1), (2399, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 2399))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1048573 : Nat.Prime 1048573 :=
  Repeated53Levels.prime_of_lucas 1048573 2 5 [(2, 2), (3, 3), (7, 1), (19, 1), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_121418461963 : Nat.Prime 121418461963 :=
  Repeated53Levels.prime_of_lucas 121418461963 5 10 [(2, 1), (3, 2), (7, 1), (919, 1), (1048573, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 919)
      · exact prime_1048573)
    (by decide +kernel) (by decide +kernel)

private theorem prime_206158430209 : Nat.Prime 206158430209 :=
  Repeated53Levels.prime_of_lucas 206158430209 22 10 [(2, 36), (3, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1790087004161 : Nat.Prime 1790087004161 :=
  Repeated53Levels.prime_of_lucas 1790087004161 3 11 [(2, 23), (5, 1), (7, 2), (13, 1), (67, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2748779069441 : Nat.Prime 2748779069441 :=
  Repeated53Levels.prime_of_lucas 2748779069441 3 11 [(2, 39), (5, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4307852197889 : Nat.Prime 4307852197889 :=
  Repeated53Levels.prime_of_lucas 4307852197889 3 11 [(2, 32), (17, 1), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_15807023153153 : Nat.Prime 15807023153153 :=
  Repeated53Levels.prime_of_lucas 15807023153153 5 11 [(2, 26), (7, 2), (11, 1), (19, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_21597779918849 : Nat.Prime 21597779918849 :=
  Repeated53Levels.prime_of_lucas 21597779918849 3 12 [(2, 29), (7, 2), (821, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 821))
    (by decide +kernel) (by decide +kernel)

private theorem prime_29686813949953 : Nat.Prime 29686813949953 :=
  Repeated53Levels.prime_of_lucas 29686813949953 5 12 [(2, 40), (3, 3)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_39582418599937 : Nat.Prime 39582418599937 :=
  Repeated53Levels.prime_of_lucas 39582418599937 5 12 [(2, 42), (3, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_79164837199873 : Nat.Prime 79164837199873 :=
  Repeated53Levels.prime_of_lucas 79164837199873 5 12 [(2, 43), (3, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_762236435955713 : Nat.Prime 762236435955713 :=
  Repeated53Levels.prime_of_lucas 762236435955713 3 13 [(2, 38), (47, 1), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_91463 : Nat.Prime 91463 :=
  Repeated53Levels.prime_of_lucas 91463 5 5 [(2, 1), (7, 1), (47, 1), (139, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 139))
    (by decide +kernel) (by decide +kernel)

private theorem prime_182927 : Nat.Prime 182927 :=
  Repeated53Levels.prime_of_lucas 182927 5 5 [(2, 1), (91463, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_91463)
    (by decide +kernel) (by decide +kernel)

private theorem prime_9878059 : Nat.Prime 9878059 :=
  Repeated53Levels.prime_of_lucas 9878059 3 6 [(2, 1), (3, 3), (182927, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_182927)
    (by decide +kernel) (by decide +kernel)

private theorem prime_88290091343 : Nat.Prime 88290091343 :=
  Repeated53Levels.prime_of_lucas 88290091343 5 10 [(2, 1), (41, 1), (109, 1), (9878059, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 109)
      · exact prime_9878059)
    (by decide +kernel) (by decide +kernel)

private theorem prime_67178694441609899 : Nat.Prime 67178694441609899 :=
  Repeated53Levels.prime_of_lucas 67178694441609899 2 14 [(2, 1), (7, 1), (17, 1), (23, 1), (139, 1), (88290091343, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 139)
      · exact prime_88290091343)
    (by decide +kernel) (by decide +kernel)

private theorem prime_106573463057072129 : Nat.Prime 106573463057072129 :=
  Repeated53Levels.prime_of_lucas 106573463057072129 3 15 [(2, 45), (13, 1), (233, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 233))
    (by decide +kernel) (by decide +kernel)

private theorem prime_403072166649659393 : Nat.Prime 403072166649659393 :=
  Repeated53Levels.prime_of_lucas 403072166649659393 3 15 [(2, 51), (179, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 179))
    (by decide +kernel) (by decide +kernel)

private theorem prime_56644868738182545409 : Nat.Prime 56644868738182545409 :=
  Repeated53Levels.prime_of_lucas 56644868738182545409 19 17 [(2, 48), (3, 1), (7, 2), (37, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_159094160436490141697 : Nat.Prime 159094160436490141697 :=
  Repeated53Levels.prime_of_lucas 159094160436490141697 3 17 [(2, 53), (17, 1), (1039, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 1039))
    (by decide +kernel) (by decide +kernel)

private theorem prime_221360928884514619393 : Nat.Prime 221360928884514619393 :=
  Repeated53Levels.prime_of_lucas 221360928884514619393 10 17 [(2, 66), (3, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_7555786372591432341913601 : Nat.Prime 7555786372591432341913601 :=
  Repeated53Levels.prime_of_lucas 7555786372591432341913601 3 21 [(2, 78), (5, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_993737023723225181608476673 : Nat.Prime 993737023723225181608476673 :=
  Repeated53Levels.prime_of_lucas 993737023723225181608476673 5 23 [(2, 81), (3, 1), (137, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 23, 29, 83, 337, 439, 3511, 20177, 35671, 191827, 25049627, 27962027, 167772161, 2088763393, 10691018753, 121418461963, 206158430209, 1790087004161, 2748779069441, 4307852197889, 15807023153153, 21597779918849, 29686813949953, 39582418599937, 79164837199873, 762236435955713, 67178694441609899, 106573463057072129, 403072166649659393, 56644868738182545409, 159094160436490141697, 221360928884514619393, 7555786372591432341913601, 993737023723225181608476673]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ≠ 970157363036161 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 29), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 83), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 337), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 439), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 3511), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 20177), by decide, by decide, by decide⟩
  · exact ⟨prime_35671, by decide, by decide, by decide⟩
  · exact ⟨prime_191827, by decide, by decide, by decide⟩
  · exact ⟨prime_25049627, by decide, by decide, by decide⟩
  · exact ⟨prime_27962027, by decide, by decide, by decide⟩
  · exact ⟨prime_167772161, by decide, by decide, by decide⟩
  · exact ⟨prime_2088763393, by decide, by decide, by decide⟩
  · exact ⟨prime_10691018753, by decide, by decide, by decide⟩
  · exact ⟨prime_121418461963, by decide, by decide, by decide⟩
  · exact ⟨prime_206158430209, by decide, by decide, by decide⟩
  · exact ⟨prime_1790087004161, by decide, by decide, by decide⟩
  · exact ⟨prime_2748779069441, by decide, by decide, by decide⟩
  · exact ⟨prime_4307852197889, by decide, by decide, by decide⟩
  · exact ⟨prime_15807023153153, by decide, by decide, by decide⟩
  · exact ⟨prime_21597779918849, by decide, by decide, by decide⟩
  · exact ⟨prime_29686813949953, by decide, by decide, by decide⟩
  · exact ⟨prime_39582418599937, by decide, by decide, by decide⟩
  · exact ⟨prime_79164837199873, by decide, by decide, by decide⟩
  · exact ⟨prime_762236435955713, by decide, by decide, by decide⟩
  · exact ⟨prime_67178694441609899, by decide, by decide, by decide⟩
  · exact ⟨prime_106573463057072129, by decide, by decide, by decide⟩
  · exact ⟨prime_403072166649659393, by decide, by decide, by decide⟩
  · exact ⟨prime_56644868738182545409, by decide, by decide, by decide⟩
  · exact ⟨prime_159094160436490141697, by decide, by decide, by decide⟩
  · exact ⟨prime_221360928884514619393, by decide, by decide, by decide⟩
  · exact ⟨prime_7555786372591432341913601, by decide, by decide, by decide⟩
  · exact ⟨prime_993737023723225181608476673, by decide, by decide, by decide⟩

/-- Every listed dyadic level would force a third repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qn : 970157363036161 ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161) :
    ∀ d ∈ ([17, 19, 21, 22, 25, 28, 30, 35, 36, 37, 39, 41, 44, 45, 47, 52, 63, 75, 78] : List ℕ),
      n.factorization 970157363036161 % (2*2^d) ≠ 2^d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h qn cover ordinary (q := 10691018753) (p := 10691018753) (r := 13)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (131072*1) 10691018753 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 167772161) (p := 27962027) (r := 3)
      [27962027] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (524288*1) 167772161 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 1790087004161) (p := 1790087004161) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2097152*1) 1790087004161 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 2088763393) (p := 20177) (r := 3)
      [20177] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (4194304*1) 2088763393 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 15807023153153) (p := 15807023153153) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (33554432*1) 15807023153153 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 21597779918849) (p := 21597779918849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (268435456*1) 21597779918849 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 4307852197889) (p := 4307852197889) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1073741824*1) 4307852197889 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 206158430209) (p := 25049627) (r := 3)
      [25049627] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (34359738368*1) 206158430209 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 762236435955713) (p := 17) (r := 3)
      [191827, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (68719476736*1) 762236435955713 10
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 2748779069441) (p := 2748779069441) (s := 23) (r := 3)
      [] [23] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (137438953472*1) 2748779069441 10
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 29686813949953) (p := 5) (s := 11) (r := 3)
      [3511, 439, 5] [3511, 439, 11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (549755813888*1) 29686813949953 10
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 79164837199873) (p := 337) (r := 13)
      [39582418599937, 121418461963, 337] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2199023255552*1) 79164837199873 11
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 106573463057072129) (p := 106573463057072129) (s := 5) (r := 3)
      [] [5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (17592186044416*1) 106573463057072129 12
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 403072166649659393) (p := 67178694441609899) (r := 3)
      [67178694441609899] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (35184372088832*1) 403072166649659393 12
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 56644868738182545409) (p := 35671) (r := 7)
      [35671] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (140737488355328*1) 56644868738182545409 12
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 159094160436490141697) (p := 159094160436490141697) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (4503599627370496*1) 159094160436490141697 14
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 221360928884514619393) (p := 29) (s := 5) (r := 3)
      [29] [29, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (9223372036854775808*1) 221360928884514619393 16
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 7555786372591432341913601) (p := 7555786372591432341913601) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (37778931862957161709568*1) 7555786372591432341913601 19
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 993737023723225181608476673) (p := 993737023723225181608476673) (s := 83) (r := 7)
      [] [83] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (302231454903657293676544*1) 993737023723225181608476673 20
      (by norm_num) (by norm_num) (by decide +kernel)

end UnitarySecondaryPureLevels
