import Unitary53OddPaths

/-! Odd-cofactor obstructions at dyadic level 26 of the exponent of 53. -/
namespace Unitary53OddLevel26

open Unitary53OddPaths

private theorem prime_235607 : Nat.Prime 235607 :=
  Repeated53Levels.prime_of_lucas 235607 5 5 [(2, 1), (7, 1), (16829, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 16829))
    (by decide +kernel) (by decide +kernel)

private theorem prime_640584611 : Nat.Prime 640584611 :=
  Repeated53Levels.prime_of_lucas 640584611 2 8 [(2, 1), (5, 1), (3331, 1), (19231, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 3331)
      · exact (by norm_num : Nat.Prime 19231))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2281701377 : Nat.Prime 2281701377 :=
  Repeated53Levels.prime_of_lucas 2281701377 3 8 [(2, 27), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8858370049 : Nat.Prime 8858370049 :=
  Repeated53Levels.prime_of_lucas 8858370049 23 9 [(2, 28), (3, 1), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9529458689 : Nat.Prime 9529458689 :=
  Repeated53Levels.prime_of_lucas 9529458689 3 9 [(2, 27), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_10871635969 : Nat.Prime 10871635969 :=
  Repeated53Levels.prime_of_lucas 10871635969 7 9 [(2, 27), (3, 4)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_14092861441 : Nat.Prime 14092861441 :=
  Repeated53Levels.prime_of_lucas 14092861441 19 9 [(2, 27), (3, 1), (5, 1), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4835357 : Nat.Prime 4835357 :=
  Repeated53Levels.prime_of_lucas 4835357 2 6 [(2, 2), (191, 1), (6329, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 191)
      · exact (by norm_num : Nat.Prime 6329))
    (by decide +kernel) (by decide +kernel)

private theorem prime_195870641357 : Nat.Prime 195870641357 :=
  Repeated53Levels.prime_of_lucas 195870641357 2 10 [(2, 2), (13, 1), (19, 1), (41, 1), (4835357, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_4835357)
    (by decide +kernel) (by decide +kernel)

private theorem prime_203608293377 : Nat.Prime 203608293377 :=
  Repeated53Levels.prime_of_lucas 203608293377 3 10 [(2, 27), (37, 1), (41, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_240786604033 : Nat.Prime 240786604033 :=
  Repeated53Levels.prime_of_lucas 240786604033 5 10 [(2, 28), (3, 1), (13, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_333665271809 : Nat.Prime 333665271809 :=
  Repeated53Levels.prime_of_lucas 333665271809 3 10 [(2, 28), (11, 1), (113, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem prime_352321536001 : Nat.Prime 352321536001 :=
  Repeated53Levels.prime_of_lucas 352321536001 11 10 [(2, 27), (3, 1), (5, 3), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_368696098817 : Nat.Prime 368696098817 :=
  Repeated53Levels.prime_of_lucas 368696098817 5 10 [(2, 27), (41, 1), (67, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1958706413569 : Nat.Prime 1958706413569 :=
  Repeated53Levels.prime_of_lucas 1958706413569 7 11 [(2, 26), (3, 3), (23, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2541949550593 : Nat.Prime 2541949550593 :=
  Repeated53Levels.prime_of_lucas 2541949550593 5 11 [(2, 27), (3, 1), (59, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3917412827137 : Nat.Prime 3917412827137 :=
  Repeated53Levels.prime_of_lucas 3917412827137 5 11 [(2, 27), (3, 3), (23, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6146500853761 : Nat.Prime 6146500853761 :=
  Repeated53Levels.prime_of_lucas 6146500853761 17 11 [(2, 27), (3, 1), (5, 1), (43, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9475234725889 : Nat.Prime 9475234725889 :=
  Repeated53Levels.prime_of_lucas 9475234725889 17 11 [(2, 29), (3, 2), (37, 1), (53, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 11, 17, 29, 101, 229, 587, 1009, 1373, 14669, 235607, 640584611, 2281701377, 8858370049, 9529458689, 10871635969, 14092861441, 195870641357, 203608293377, 240786604033, 333665271809, 352321536001, 368696098817, 1958706413569, 2541949550593, 3917412827137, 6146500853761, 9475234725889]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 29), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 101), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 229), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 587), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1009), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1373), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 14669), by decide, by decide⟩
  · exact ⟨prime_235607, by decide, by decide⟩
  · exact ⟨prime_640584611, by decide, by decide⟩
  · exact ⟨prime_2281701377, by decide, by decide⟩
  · exact ⟨prime_8858370049, by decide, by decide⟩
  · exact ⟨prime_9529458689, by decide, by decide⟩
  · exact ⟨prime_10871635969, by decide, by decide⟩
  · exact ⟨prime_14092861441, by decide, by decide⟩
  · exact ⟨prime_195870641357, by decide, by decide⟩
  · exact ⟨prime_203608293377, by decide, by decide⟩
  · exact ⟨prime_240786604033, by decide, by decide⟩
  · exact ⟨prime_333665271809, by decide, by decide⟩
  · exact ⟨prime_352321536001, by decide, by decide⟩
  · exact ⟨prime_368696098817, by decide, by decide⟩
  · exact ⟨prime_1958706413569, by decide, by decide⟩
  · exact ⟨prime_2541949550593, by decide, by decide⟩
  · exact ⟨prime_3917412827137, by decide, by decide⟩
  · exact ⟨prime_6146500853761, by decide, by decide⟩
  · exact ⟨prime_9475234725889, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([17, 21, 25, 33, 37, 41, 43, 47, 53, 69, 71, 81, 107, 113] : List ℕ),
      n.factorization 53 % (2*(67108864*d)) ≠ 67108864*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply meeting_paths h unique ordinary (q := 2281701377) (p := 2281701377) (s := 11) (r := 3)
      [] [11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*17) 2281701377 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 14092861441) (p := 640584611) (r := 3)
      [640584611] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*21) 14092861441 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 352321536001) (p := 587) (r := 7)
      [587] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*25) 352321536001 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 8858370049) (p := 8858370049) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*33) 8858370049 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 203608293377) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*37) 203608293377 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 368696098817) (p := 368696098817) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*41) 368696098817 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 6146500853761) (p := 1373) (s := 5) (r := 3)
      [1373] [1373, 229, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*43) 6146500853761 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 3917412827137) (p := 5) (s := 195870641357) (r := 3)
      [1958706413569, 5] [1958706413569, 195870641357] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*47) 3917412827137 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 9475234725889) (p := 5) (s := 235607) (r := 3)
      [5] [235607] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*53) 9475234725889 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 240786604033) (p := 240786604033) (r := 29)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*69) 240786604033 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 9529458689) (p := 9529458689) (s := 5) (r := 3)
      [] [5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*71) 9529458689 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 10871635969) (p := 14669) (r := 3)
      [14669] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*81) 10871635969 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 2541949550593) (p := 17) (r := 3)
      [1009, 101, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*107) 2541949550593 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 333665271809) (p := 333665271809) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*113) 333665271809 9
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel26
