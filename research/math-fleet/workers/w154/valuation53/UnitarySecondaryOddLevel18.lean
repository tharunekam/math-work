import UnitarySecondaryOddPaths

/-! Odd-cofactor obstructions at dyadic level 18 of the second exponent. -/
namespace UnitarySecondaryOddLevel18

open UnitarySecondaryOddPaths

private theorem prime_14942209 : Nat.Prime 14942209 :=
  Repeated53Levels.prime_of_lucas 14942209 11 6 [(2, 18), (3, 1), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_29884417 : Nat.Prime 29884417 :=
  Repeated53Levels.prime_of_lucas 29884417 5 7 [(2, 19), (3, 1), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_37224449 : Nat.Prime 37224449 :=
  Repeated53Levels.prime_of_lucas 37224449 3 7 [(2, 19), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_83443 : Nat.Prime 83443 :=
  Repeated53Levels.prime_of_lucas 83443 2 5 [(2, 1), (3, 1), (13907, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13907))
    (by decide +kernel) (by decide +kernel)

private theorem prime_17022373 : Nat.Prime 17022373 :=
  Repeated53Levels.prime_of_lucas 17022373 6 7 [(2, 2), (3, 1), (17, 1), (83443, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_83443)
    (by decide +kernel) (by decide +kernel)

private theorem prime_68089493 : Nat.Prime 68089493 :=
  Repeated53Levels.prime_of_lucas 68089493 2 7 [(2, 2), (17022373, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_17022373)
    (by decide +kernel) (by decide +kernel)

private theorem prime_159645697 : Nat.Prime 159645697 :=
  Repeated53Levels.prime_of_lucas 159645697 15 7 [(2, 18), (3, 1), (7, 1), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_175636481 : Nat.Prime 175636481 :=
  Repeated53Levels.prime_of_lucas 175636481 3 7 [(2, 19), (5, 1), (67, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_230686721 : Nat.Prime 230686721 :=
  Repeated53Levels.prime_of_lucas 230686721 6 7 [(2, 22), (5, 1), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_319291393 : Nat.Prime 319291393 :=
  Repeated53Levels.prime_of_lucas 319291393 5 8 [(2, 19), (3, 1), (7, 1), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_802160641 : Nat.Prime 802160641 :=
  Repeated53Levels.prime_of_lucas 802160641 11 8 [(2, 20), (3, 2), (5, 1), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_826190507 : Nat.Prime 826190507 :=
  Repeated53Levels.prime_of_lucas 826190507 2 8 [(2, 1), (71, 1), (233, 1), (24971, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 233)
      · exact (by norm_num : Nat.Prime 24971))
    (by decide +kernel) (by decide +kernel)

private theorem prime_42901 : Nat.Prime 42901 :=
  Repeated53Levels.prime_of_lucas 42901 6 4 [(2, 2), (3, 1), (5, 2), (11, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6692557 : Nat.Prime 6692557 :=
  Repeated53Levels.prime_of_lucas 6692557 6 6 [(2, 2), (3, 1), (13, 1), (42901, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_42901)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3132116677 : Nat.Prime 3132116677 :=
  Repeated53Levels.prime_of_lucas 3132116677 6 8 [(2, 2), (3, 2), (13, 1), (6692557, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_6692557)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3864526849 : Nat.Prime 3864526849 :=
  Repeated53Levels.prime_of_lucas 3864526849 19 8 [(2, 19), (3, 4), (7, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4957143041 : Nat.Prime 4957143041 :=
  Repeated53Levels.prime_of_lucas 4957143041 3 9 [(2, 19), (5, 1), (31, 1), (61, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_55268868097 : Nat.Prime 55268868097 :=
  Repeated53Levels.prime_of_lucas 55268868097 5 9 [(2, 19), (3, 2), (13, 1), (17, 1), (53, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private theorem prime_81435033601 : Nat.Prime 81435033601 :=
  Repeated53Levels.prime_of_lucas 81435033601 14 10 [(2, 19), (3, 1), (5, 2), (19, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_119396106241 : Nat.Prime 119396106241 :=
  Repeated53Levels.prime_of_lucas 119396106241 7 10 [(2, 20), (3, 1), (5, 1), (7591, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7591))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 11, 23, 29, 47, 89, 173, 199, 3089, 14942209, 29884417, 37224449, 68089493, 159645697, 175636481, 230686721, 319291393, 802160641, 826190507, 3132116677, 3864526849, 4957143041, 55268868097, 81435033601, 119396106241]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ≠ 970157363036161 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 29), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 47), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 89), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 173), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 199), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 3089), by decide, by decide, by decide⟩
  · exact ⟨prime_14942209, by decide, by decide, by decide⟩
  · exact ⟨prime_29884417, by decide, by decide, by decide⟩
  · exact ⟨prime_37224449, by decide, by decide, by decide⟩
  · exact ⟨prime_68089493, by decide, by decide, by decide⟩
  · exact ⟨prime_159645697, by decide, by decide, by decide⟩
  · exact ⟨prime_175636481, by decide, by decide, by decide⟩
  · exact ⟨prime_230686721, by decide, by decide, by decide⟩
  · exact ⟨prime_319291393, by decide, by decide, by decide⟩
  · exact ⟨prime_802160641, by decide, by decide, by decide⟩
  · exact ⟨prime_826190507, by decide, by decide, by decide⟩
  · exact ⟨prime_3132116677, by decide, by decide, by decide⟩
  · exact ⟨prime_3864526849, by decide, by decide, by decide⟩
  · exact ⟨prime_4957143041, by decide, by decide, by decide⟩
  · exact ⟨prime_55268868097, by decide, by decide, by decide⟩
  · exact ⟨prime_81435033601, by decide, by decide, by decide⟩
  · exact ⟨prime_119396106241, by decide, by decide, by decide⟩

/-- Each listed divisor of the odd part would force a third repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qn : 970157363036161 ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161) :
    ∀ d ∈ ([5, 9, 11, 13, 29, 51, 57, 61, 67, 71, 109] : List ℕ),
      n.factorization 970157363036161 % (2*(262144*d)) ≠ 262144*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply meeting_paths h qn cover ordinary (q := 119396106241) (p := 23) (s := 47) (r := 3)
      [23] [47] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*5) 119396106241 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 802160641) (p := 199) (r := 5)
      [199] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*9) 802160641 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 230686721) (p := 230686721) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*11) 230686721 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 3864526849) (p := 3864526849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*13) 3864526849 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 319291393) (p := 3089) (s := 5) (r := 3)
      [159645697, 3089] [159645697, 3089, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*29) 319291393 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 55268868097) (p := 173) (s := 29) (r := 3)
      [173] [173, 29] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*51) 55268868097 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 29884417) (p := 89) (r := 3)
      [14942209, 89] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*57) 29884417 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 4957143041) (p := 4957143041) (s := 826190507) (r := 3)
      [] [826190507] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*61) 4957143041 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 175636481) (p := 175636481) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*67) 175636481 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 37224449) (p := 37224449) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*71) 37224449 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 81435033601) (p := 68089493) (s := 11) (r := 3)
      [3132116677, 68089493] [3132116677, 68089493, 11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (262144*109) 81435033601 7
      (by norm_num) (by norm_num) (by decide +kernel)

end UnitarySecondaryOddLevel18
