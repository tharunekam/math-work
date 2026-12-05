import UnitarySecondaryOddPaths

/-! Odd-cofactor obstructions at dyadic level 10 of the second exponent. -/
namespace UnitarySecondaryOddLevel10

open UnitarySecondaryOddPaths

private theorem prime_59393 : Nat.Prime 59393 :=
  Repeated53Levels.prime_of_lucas 59393 5 4 [(2, 11), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_60161 : Nat.Prime 60161 :=
  Repeated53Levels.prime_of_lucas 60161 3 4 [(2, 8), (5, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_64853 : Nat.Prime 64853 :=
  Repeated53Levels.prime_of_lucas 64853 2 4 [(2, 2), (31, 1), (523, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 523))
    (by decide +kernel) (by decide +kernel)

private theorem prime_129707 : Nat.Prime 129707 :=
  Repeated53Levels.prime_of_lucas 129707 2 5 [(2, 1), (64853, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_64853)
    (by decide +kernel) (by decide +kernel)

private theorem prime_151553 : Nat.Prime 151553 :=
  Repeated53Levels.prime_of_lucas 151553 3 5 [(2, 12), (37, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_158611 : Nat.Prime 158611 :=
  Repeated53Levels.prime_of_lucas 158611 2 5 [(2, 1), (3, 1), (5, 1), (17, 1), (311, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 311))
    (by decide +kernel) (by decide +kernel)

private theorem prime_471041 : Nat.Prime 471041 :=
  Repeated53Levels.prime_of_lucas 471041 6 5 [(2, 12), (5, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_495617 : Nat.Prime 495617 :=
  Repeated53Levels.prime_of_lucas 495617 3 5 [(2, 12), (11, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_765953 : Nat.Prime 765953 :=
  Repeated53Levels.prime_of_lucas 765953 3 5 [(2, 12), (11, 1), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_778241 : Nat.Prime 778241 :=
  Repeated53Levels.prime_of_lucas 778241 6 5 [(2, 13), (5, 1), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3505981 : Nat.Prime 3505981 :=
  Repeated53Levels.prime_of_lucas 3505981 6 6 [(2, 2), (3, 1), (5, 1), (71, 1), (823, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 823))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3926017 : Nat.Prime 3926017 :=
  Repeated53Levels.prime_of_lucas 3926017 5 6 [(2, 11), (3, 3), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6307841 : Nat.Prime 6307841 :=
  Repeated53Levels.prime_of_lucas 6307841 3 6 [(2, 14), (5, 1), (7, 1), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_63987713 : Nat.Prime 63987713 :=
  Repeated53Levels.prime_of_lucas 63987713 3 7 [(2, 13), (73, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_147251201 : Nat.Prime 147251201 :=
  Repeated53Levels.prime_of_lucas 147251201 3 7 [(2, 13), (5, 2), (719, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 719))
    (by decide +kernel) (by decide +kernel)

private theorem prime_154132481 : Nat.Prime 154132481 :=
  Repeated53Levels.prime_of_lucas 154132481 6 7 [(2, 13), (5, 1), (53, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 53)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_211587073 : Nat.Prime 211587073 :=
  Repeated53Levels.prime_of_lucas 211587073 5 7 [(2, 12), (3, 1), (67, 1), (257, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 67)
      · exact (by norm_num : Nat.Prime 257))
    (by decide +kernel) (by decide +kernel)

private theorem prime_569997313 : Nat.Prime 569997313 :=
  Repeated53Levels.prime_of_lucas 569997313 11 8 [(2, 11), (3, 1), (113, 1), (821, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 113)
      · exact (by norm_num : Nat.Prime 821))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 17, 23, 29, 199, 239, 251, 521, 1229, 2087, 3011, 12043, 12289, 59393, 60161, 129707, 151553, 158611, 471041, 495617, 765953, 778241, 3505981, 3926017, 6307841, 63987713, 147251201, 154132481, 211587073, 569997313]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ≠ 970157363036161 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 29), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 199), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 239), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 251), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 521), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1229), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 2087), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 3011), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 12043), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 12289), by decide, by decide, by decide⟩
  · exact ⟨prime_59393, by decide, by decide, by decide⟩
  · exact ⟨prime_60161, by decide, by decide, by decide⟩
  · exact ⟨prime_129707, by decide, by decide, by decide⟩
  · exact ⟨prime_151553, by decide, by decide, by decide⟩
  · exact ⟨prime_158611, by decide, by decide, by decide⟩
  · exact ⟨prime_471041, by decide, by decide, by decide⟩
  · exact ⟨prime_495617, by decide, by decide, by decide⟩
  · exact ⟨prime_765953, by decide, by decide, by decide⟩
  · exact ⟨prime_778241, by decide, by decide, by decide⟩
  · exact ⟨prime_3505981, by decide, by decide, by decide⟩
  · exact ⟨prime_3926017, by decide, by decide, by decide⟩
  · exact ⟨prime_6307841, by decide, by decide, by decide⟩
  · exact ⟨prime_63987713, by decide, by decide, by decide⟩
  · exact ⟨prime_147251201, by decide, by decide, by decide⟩
  · exact ⟨prime_154132481, by decide, by decide, by decide⟩
  · exact ⟨prime_211587073, by decide, by decide, by decide⟩
  · exact ⟨prime_569997313, by decide, by decide, by decide⟩

/-- Each listed divisor of the odd part would force a third repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qn : 970157363036161 ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161) :
    ∀ d ∈ ([3, 17, 25, 29, 37, 53, 55, 67, 71, 95, 107, 113, 115, 121] : List ℕ),
      n.factorization 970157363036161 % (2*(1024*d)) ≠ 1024*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply meeting_paths h qn cover ordinary (q := 12289) (p := 12289) (s := 1229) (r := 5)
      [] [1229] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*3) 12289 3
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 765953) (p := 765953) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*17) 765953 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 147251201) (p := 199) (r := 5)
      [3505981, 199] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*25) 147251201 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 59393) (p := 521) (r := 3)
      [521] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*29) 59393 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 151553) (p := 151553) (s := 29) (r := 3)
      [] [29] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*37) 151553 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 154132481) (p := 154132481) (s := 60161) (r := 3)
      [] [60161] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*53) 154132481 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 6307841) (p := 6307841) (s := 23) (r := 3)
      [] [23] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*55) 6307841 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 211587073) (p := 2087) (r := 3)
      [158611, 2087] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*67) 211587073 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 3926017) (p := 251) (r := 3)
      [12043, 3011, 251] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*71) 3926017 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 778241) (p := 129707) (r := 3)
      [129707] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*95) 778241 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 63987713) (p := 63987713) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*107) 63987713 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 569997313) (p := 239) (s := 5) (r := 3)
      [239] [239, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*113) 569997313 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 471041) (p := 471041) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*115) 471041 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 495617) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (1024*121) 495617 5
      (by norm_num) (by norm_num) (by decide +kernel)

end UnitarySecondaryOddLevel10
