import UnitarySecondaryOddPaths

/-! Odd-cofactor obstructions at dyadic level 11 of the second exponent. -/
namespace UnitarySecondaryOddLevel11

open UnitarySecondaryOddPaths

private theorem prime_40559 : Nat.Prime 40559 :=
  Repeated53Levels.prime_of_lucas 40559 7 4 [(2, 1), (7, 1), (2897, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 2897))
    (by decide +kernel) (by decide +kernel)

private theorem prime_61441 : Nat.Prime 61441 :=
  Repeated53Levels.prime_of_lucas 61441 17 4 [(2, 12), (3, 1), (5, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_176129 : Nat.Prime 176129 :=
  Repeated53Levels.prime_of_lucas 176129 3 5 [(2, 12), (43, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_249857 : Nat.Prime 249857 :=
  Repeated53Levels.prime_of_lucas 249857 3 5 [(2, 12), (61, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_380929 : Nat.Prime 380929 :=
  Repeated53Levels.prime_of_lucas 380929 7 5 [(2, 12), (3, 1), (31, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

private theorem prime_814043 : Nat.Prime 814043 :=
  Repeated53Levels.prime_of_lucas 814043 2 5 [(2, 1), (191, 1), (2131, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 191)
      · exact (by norm_num : Nat.Prime 2131))
    (by decide +kernel) (by decide +kernel)

private theorem prime_906949 : Nat.Prime 906949 :=
  Repeated53Levels.prime_of_lucas 906949 2 5 [(2, 2), (3, 2), (7, 1), (59, 1), (61, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_925697 : Nat.Prime 925697 :=
  Repeated53Levels.prime_of_lucas 925697 3 5 [(2, 13), (113, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1033421 : Nat.Prime 1033421 :=
  Repeated53Levels.prime_of_lucas 1033421 2 5 [(2, 2), (5, 1), (163, 1), (317, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 163)
      · exact (by norm_num : Nat.Prime 317))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1093633 : Nat.Prime 1093633 :=
  Repeated53Levels.prime_of_lucas 1093633 10 6 [(2, 12), (3, 1), (89, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 89))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1130497 : Nat.Prime 1130497 :=
  Repeated53Levels.prime_of_lucas 1130497 5 6 [(2, 14), (3, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1785857 : Nat.Prime 1785857 :=
  Repeated53Levels.prime_of_lucas 1785857 3 6 [(2, 14), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3870721 : Nat.Prime 3870721 :=
  Repeated53Levels.prime_of_lucas 3870721 41 6 [(2, 12), (3, 3), (5, 1), (7, 1)]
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

private theorem prime_3993601 : Nat.Prime 3993601 :=
  Repeated53Levels.prime_of_lucas 3993601 11 6 [(2, 12), (3, 1), (5, 2), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5779457 : Nat.Prime 5779457 :=
  Repeated53Levels.prime_of_lucas 5779457 3 6 [(2, 12), (17, 1), (83, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

private theorem prime_7548929 : Nat.Prime 7548929 :=
  Repeated53Levels.prime_of_lucas 7548929 3 6 [(2, 12), (19, 1), (97, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_10334209 : Nat.Prime 10334209 :=
  Repeated53Levels.prime_of_lucas 10334209 13 6 [(2, 12), (3, 1), (29, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11599873 : Nat.Prime 11599873 :=
  Repeated53Levels.prime_of_lucas 11599873 7 6 [(2, 16), (3, 1), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_13381633 : Nat.Prime 13381633 :=
  Repeated53Levels.prime_of_lucas 13381633 13 6 [(2, 12), (3, 3), (11, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_23580673 : Nat.Prime 23580673 :=
  Repeated53Levels.prime_of_lucas 23580673 15 7 [(2, 12), (3, 1), (19, 1), (101, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 101))
    (by decide +kernel) (by decide +kernel)

private theorem prime_37773313 : Nat.Prime 37773313 :=
  Repeated53Levels.prime_of_lucas 37773313 5 7 [(2, 13), (3, 1), (29, 1), (53, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private theorem prime_135131137 : Nat.Prime 135131137 :=
  Repeated53Levels.prime_of_lucas 135131137 5 7 [(2, 12), (3, 1), (7, 1), (1571, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 1571))
    (by decide +kernel) (by decide +kernel)

private theorem prime_146501633 : Nat.Prime 146501633 :=
  Repeated53Levels.prime_of_lucas 146501633 3 7 [(2, 12), (47, 1), (761, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 761))
    (by decide +kernel) (by decide +kernel)

private theorem prime_387973121 : Nat.Prime 387973121 :=
  Repeated53Levels.prime_of_lucas 387973121 6 8 [(2, 21), (5, 1), (37, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1341407233 : Nat.Prime 1341407233 :=
  Repeated53Levels.prime_of_lucas 1341407233 7 8 [(2, 14), (3, 2), (11, 1), (827, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 827))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 11, 13, 17, 19, 31, 37, 67, 71, 107, 149, 223, 311, 881, 991, 3329, 7639, 12941, 13249, 13337, 15277, 26489, 40559, 61441, 176129, 249857, 380929, 814043, 906949, 925697, 1033421, 1093633, 1130497, 1785857, 3870721, 3993601, 5779457, 7548929, 10334209, 11599873, 13381633, 23580673, 37773313, 135131137, 146501633, 387973121, 1341407233]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ≠ 970157363036161 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 31), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 37), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 67), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 149), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 223), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 311), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 881), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 991), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 3329), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7639), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 12941), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13249), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13337), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 15277), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 26489), by decide, by decide, by decide⟩
  · exact ⟨prime_40559, by decide, by decide, by decide⟩
  · exact ⟨prime_61441, by decide, by decide, by decide⟩
  · exact ⟨prime_176129, by decide, by decide, by decide⟩
  · exact ⟨prime_249857, by decide, by decide, by decide⟩
  · exact ⟨prime_380929, by decide, by decide, by decide⟩
  · exact ⟨prime_814043, by decide, by decide, by decide⟩
  · exact ⟨prime_906949, by decide, by decide, by decide⟩
  · exact ⟨prime_925697, by decide, by decide, by decide⟩
  · exact ⟨prime_1033421, by decide, by decide, by decide⟩
  · exact ⟨prime_1093633, by decide, by decide, by decide⟩
  · exact ⟨prime_1130497, by decide, by decide, by decide⟩
  · exact ⟨prime_1785857, by decide, by decide, by decide⟩
  · exact ⟨prime_3870721, by decide, by decide, by decide⟩
  · exact ⟨prime_3993601, by decide, by decide, by decide⟩
  · exact ⟨prime_5779457, by decide, by decide, by decide⟩
  · exact ⟨prime_7548929, by decide, by decide, by decide⟩
  · exact ⟨prime_10334209, by decide, by decide, by decide⟩
  · exact ⟨prime_11599873, by decide, by decide, by decide⟩
  · exact ⟨prime_13381633, by decide, by decide, by decide⟩
  · exact ⟨prime_23580673, by decide, by decide, by decide⟩
  · exact ⟨prime_37773313, by decide, by decide, by decide⟩
  · exact ⟨prime_135131137, by decide, by decide, by decide⟩
  · exact ⟨prime_146501633, by decide, by decide, by decide⟩
  · exact ⟨prime_387973121, by decide, by decide, by decide⟩
  · exact ⟨prime_1341407233, by decide, by decide, by decide⟩

/-- Each listed divisor of the odd part would force a third repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qn : 970157363036161 ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161) :
    ∀ d ∈ ([5, 21, 27, 29, 37, 39, 43, 47, 53, 59, 61, 69, 83, 89, 93, 97, 99, 101, 109, 113, 121] : List ℕ),
      n.factorization 970157363036161 % (2*(2048*d)) ≠ 2048*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply meeting_paths h qn cover ordinary (q := 61441) (p := 61441) (s := 991) (r := 31)
      [] [991] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*5) 61441 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 135131137) (p := 881) (r := 3)
      [814043, 881] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*21) 135131137 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 3870721) (p := 149) (r := 5)
      [149] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*27) 3870721 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 10334209) (p := 13249) (r := 5)
      [1033421, 13249] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*29) 10334209 4
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 387973121) (p := 387973121) (s := 311) (r := 3)
      [] [311] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*37) 387973121 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 3993601) (p := 17) (r := 3)
      [67, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*39) 3993601 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 176129) (p := 176129) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*43) 176129 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 146501633) (p := 146501633) (r := 223)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*47) 146501633 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 37773313) (p := 26489) (s := 5) (r := 3)
      [26489] [26489, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*53) 37773313 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 11599873) (p := 40559) (r := 13)
      [40559] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*59) 11599873 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 249857) (p := 249857) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*61) 249857 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 1130497) (p := 19) (s := 7639) (r := 5)
      [37, 19] [15277, 7639] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*69) 1130497 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 5779457) (p := 5779457) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*83) 5779457 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 1093633) (p := 13337) (r := 3)
      [13337] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*89) 1093633 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h qn cover ordinary (q := 380929) (p := 5) (s := 11) (r := 3)
      [5] [11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*93) 380929 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 7548929) (p := 7548929) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*97) 7548929 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 1341407233) (p := 3329) (r := 3)
      [3329] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*99) 1341407233 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 23580673) (p := 906949) (r := 5)
      [906949] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*101) 23580673 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 1785857) (p := 12941) (r := 3)
      [12941] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*109) 1785857 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 925697) (p := 71) (r := 3)
      [71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*113) 925697 5
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h qn cover ordinary (q := 13381633) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2048*121) 13381633 5
      (by norm_num) (by norm_num) (by decide +kernel)

end UnitarySecondaryOddLevel11
