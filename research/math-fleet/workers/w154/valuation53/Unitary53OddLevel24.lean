import Unitary53OddPaths

/-! Odd-cofactor obstructions at dyadic level 24 of the exponent of 53. -/
namespace Unitary53OddLevel24

open Unitary53OddPaths

private theorem prime_113177 : Nat.Prime 113177 :=
  Repeated53Levels.prime_of_lucas 113177 3 5 [(2, 3), (7, 1), (43, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2885681153 : Nat.Prime 2885681153 :=
  Repeated53Levels.prime_of_lucas 2885681153 3 8 [(2, 26), (43, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4194304001 : Nat.Prime 4194304001 :=
  Repeated53Levels.prime_of_lucas 4194304001 3 8 [(2, 25), (5, 3)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11341398017 : Nat.Prime 11341398017 :=
  Repeated53Levels.prime_of_lucas 11341398017 3 9 [(2, 26), (13, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_23957864449 : Nat.Prime 23957864449 :=
  Repeated53Levels.prime_of_lucas 23957864449 22 9 [(2, 26), (3, 1), (7, 1), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_26944208897 : Nat.Prime 26944208897 :=
  Repeated53Levels.prime_of_lucas 26944208897 3 9 [(2, 25), (11, 1), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_35903242241 : Nat.Prime 35903242241 :=
  Repeated53Levels.prime_of_lucas 35903242241 3 9 [(2, 26), (5, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_42446356481 : Nat.Prime 42446356481 :=
  Repeated53Levels.prime_of_lucas 42446356481 6 9 [(2, 25), (5, 1), (11, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_61371056129 : Nat.Prime 61371056129 :=
  Repeated53Levels.prime_of_lucas 61371056129 3 9 [(2, 25), (31, 1), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_77879836673 : Nat.Prime 77879836673 :=
  Repeated53Levels.prime_of_lucas 77879836673 3 10 [(2, 25), (11, 1), (211, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 211))
    (by decide +kernel) (by decide +kernel)

private theorem prime_192971538433 : Nat.Prime 192971538433 :=
  Repeated53Levels.prime_of_lucas 192971538433 5 10 [(2, 25), (3, 4), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_315176779777 : Nat.Prime 315176779777 :=
  Repeated53Levels.prime_of_lucas 315176779777 5 10 [(2, 25), (3, 1), (31, 1), (101, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 101))
    (by decide +kernel) (by decide +kernel)

private theorem prime_483854909441 : Nat.Prime 483854909441 :=
  Repeated53Levels.prime_of_lucas 483854909441 11 10 [(2, 27), (5, 1), (7, 1), (103, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3341786546177 : Nat.Prime 3341786546177 :=
  Repeated53Levels.prime_of_lucas 3341786546177 3 11 [(2, 25), (13, 1), (47, 1), (163, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 163))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4008915763201 : Nat.Prime 4008915763201 :=
  Repeated53Levels.prime_of_lucas 4008915763201 7 11 [(2, 25), (3, 4), (5, 2), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 11, 17, 23, 107, 197, 1087, 1451, 2267, 10529, 113177, 2885681153, 4194304001, 11341398017, 23957864449, 26944208897, 35903242241, 42446356481, 61371056129, 77879836673, 192971538433, 315176779777, 483854909441, 3341786546177, 4008915763201]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 197), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1087), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1451), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 2267), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 10529), by decide, by decide⟩
  · exact ⟨prime_113177, by decide, by decide⟩
  · exact ⟨prime_2885681153, by decide, by decide⟩
  · exact ⟨prime_4194304001, by decide, by decide⟩
  · exact ⟨prime_11341398017, by decide, by decide⟩
  · exact ⟨prime_23957864449, by decide, by decide⟩
  · exact ⟨prime_26944208897, by decide, by decide⟩
  · exact ⟨prime_35903242241, by decide, by decide⟩
  · exact ⟨prime_42446356481, by decide, by decide⟩
  · exact ⟨prime_61371056129, by decide, by decide⟩
  · exact ⟨prime_77879836673, by decide, by decide⟩
  · exact ⟨prime_192971538433, by decide, by decide⟩
  · exact ⟨prime_315176779777, by decide, by decide⟩
  · exact ⟨prime_483854909441, by decide, by decide⟩
  · exact ⟨prime_3341786546177, by decide, by decide⟩
  · exact ⟨prime_4008915763201, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([3, 11, 13, 17, 23, 31, 35, 43, 47, 59, 71, 73, 107, 125] : List ℕ),
      n.factorization 53 % (2*(16777216*d)) ≠ 16777216*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h unique ordinary (q := 4008915763201) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*3) 4008915763201 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 77879836673) (p := 77879836673) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*11) 77879836673 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 11341398017) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*13) 11341398017 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 23957864449) (p := 23957864449) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*17) 23957864449 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 42446356481) (p := 17) (r := 3)
      [1087, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*23) 42446356481 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 315176779777) (p := 2267) (r := 3)
      [2267] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*31) 315176779777 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 483854909441) (p := 10529) (r := 3)
      [10529] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*35) 483854909441 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 2885681153) (p := 2885681153) (s := 23) (r := 3)
      [] [23] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*43) 2885681153 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 3341786546177) (p := 3341786546177) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*47) 3341786546177 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 61371056129) (p := 61371056129) (s := 5) (r := 3)
      [] [5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*59) 61371056129 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 192971538433) (p := 1451) (r := 11)
      [113177, 1451] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*71) 192971538433 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 26944208897) (p := 197) (r := 3)
      [197] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*73) 26944208897 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 35903242241) (p := 35903242241) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*107) 35903242241 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 4194304001) (p := 4194304001) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*125) 4194304001 8
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel24
