import UnitarySecondaryOddPaths

/-! Odd-cofactor obstructions at dyadic level 7 of the second exponent. -/
namespace UnitarySecondaryOddLevel7

open UnitarySecondaryOddPaths

private theorem prime_30977 : Nat.Prime 30977 :=
  Repeated53Levels.prime_of_lucas 30977 3 4 [(2, 8), (11, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_37889 : Nat.Prime 37889 :=
  Repeated53Levels.prime_of_lucas 37889 3 4 [(2, 10), (37, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_44587 : Nat.Prime 44587 :=
  Repeated53Levels.prime_of_lucas 44587 3 4 [(2, 1), (3, 2), (2477, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 2477))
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

private theorem prime_267521 : Nat.Prime 267521 :=
  Repeated53Levels.prime_of_lucas 267521 3 5 [(2, 8), (5, 1), (11, 1), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_307969 : Nat.Prime 307969 :=
  Repeated53Levels.prime_of_lucas 307969 11 5 [(2, 8), (3, 1), (401, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 401))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3053569 : Nat.Prime 3053569 :=
  Repeated53Levels.prime_of_lucas 3053569 11 6 [(2, 11), (3, 1), (7, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3202049 : Nat.Prime 3202049 :=
  Repeated53Levels.prime_of_lucas 3202049 3 6 [(2, 10), (53, 1), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 53)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_13220609 : Nat.Prime 13220609 :=
  Repeated53Levels.prime_of_lucas 13220609 3 6 [(2, 8), (43, 1), (1201, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 1201))
    (by decide +kernel) (by decide +kernel)

private theorem prime_19695617 : Nat.Prime 19695617 :=
  Repeated53Levels.prime_of_lucas 19695617 3 7 [(2, 11), (59, 1), (163, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 163))
    (by decide +kernel) (by decide +kernel)

private theorem prime_23803649 : Nat.Prime 23803649 :=
  Repeated53Levels.prime_of_lucas 23803649 3 7 [(2, 8), (11, 1), (79, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 79)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_490215937 : Nat.Prime 490215937 :=
  Repeated53Levels.prime_of_lucas 490215937 10 8 [(2, 9), (3, 1), (7, 1), (127, 1), (359, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 127)
      · exact (by norm_num : Nat.Prime 359))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 13, 17, 19, 71, 103, 151, 271, 283, 1291, 3329, 7937, 11777, 30977, 37889, 44587, 60161, 267521, 307969, 3053569, 3202049, 13220609, 19695617, 23803649, 490215937]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ≠ 970157363036161 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 103), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 151), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 271), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 283), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1291), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 3329), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7937), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11777), by decide, by decide, by decide⟩
  · exact ⟨prime_30977, by decide, by decide, by decide⟩
  · exact ⟨prime_37889, by decide, by decide, by decide⟩
  · exact ⟨prime_44587, by decide, by decide, by decide⟩
  · exact ⟨prime_60161, by decide, by decide, by decide⟩
  · exact ⟨prime_267521, by decide, by decide, by decide⟩
  · exact ⟨prime_307969, by decide, by decide, by decide⟩
  · exact ⟨prime_3053569, by decide, by decide, by decide⟩
  · exact ⟨prime_3202049, by decide, by decide, by decide⟩
  · exact ⟨prime_13220609, by decide, by decide, by decide⟩
  · exact ⟨prime_19695617, by decide, by decide, by decide⟩
  · exact ⟨prime_23803649, by decide, by decide, by decide⟩
  · exact ⟨prime_490215937, by decide, by decide, by decide⟩

/-- Each listed divisor of the odd part would force a third repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qn : 970157363036161 ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161) :
    ∀ d ∈ ([3, 7, 13, 23, 31, 37, 43, 47, 53, 55, 59, 71, 107, 121] : List ℕ),
      n.factorization 970157363036161 % (2*(128*d)) ≠ 128*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply meeting_paths h qn cover ordinary (q := 307969) (p := 307969) (s := 103) (r := 13)
      [] [103] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*3) 307969 3
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 490215937) (p := 17) (r := 3)
      [1291, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*7) 490215937 3
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 3329) (p := 3329) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*13) 3329 3
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 11777) (p := 11777) (s := 5) (r := 3)
      [] [151, 19, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*23) 11777 3
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 7937) (p := 7937) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*31) 7937 3
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 37889) (p := 37889) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*37) 37889 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 13220609) (p := 13220609) (s := 5) (r := 3)
      [] [5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*43) 13220609 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 60161) (p := 17) (r := 3)
      [271, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*47) 60161 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 3202049) (p := 3202049) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*53) 3202049 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 267521) (p := 71) (r := 3)
      [44587, 71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*55) 267521 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 19695617) (p := 19695617) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*59) 19695617 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 3053569) (p := 71) (r := 3)
      [283, 71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*71) 3053569 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 23803649) (p := 23803649) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*107) 23803649 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 30977) (p := 30977) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (128*121) 30977 4
      (by norm_num) (by norm_num) (by decide +kernel)

end UnitarySecondaryOddLevel7
