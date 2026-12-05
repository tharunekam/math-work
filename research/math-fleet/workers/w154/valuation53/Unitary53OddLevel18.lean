import Unitary53OddPaths

/-! Odd-cofactor obstructions at dyadic level 18 of the exponent of 53. -/
namespace Unitary53OddLevel18

open Unitary53OddPaths

private theorem prime_805517 : Nat.Prime 805517 :=
  Repeated53Levels.prime_of_lucas 805517 2 5 [(2, 2), (277, 1), (727, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 277)
      · exact (by norm_num : Nat.Prime 727))
    (by decide +kernel) (by decide +kernel)

private theorem prime_7340033 : Nat.Prime 7340033 :=
  Repeated53Levels.prime_of_lucas 7340033 3 6 [(2, 20), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_23068673 : Nat.Prime 23068673 :=
  Repeated53Levels.prime_of_lucas 23068673 3 7 [(2, 21), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11))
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

private theorem prime_104857601 : Nat.Prime 104857601 :=
  Repeated53Levels.prime_of_lucas 104857601 3 7 [(2, 22), (5, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_136314881 : Nat.Prime 136314881 :=
  Repeated53Levels.prime_of_lucas 136314881 3 7 [(2, 21), (5, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_329777153 : Nat.Prime 329777153 :=
  Repeated53Levels.prime_of_lucas 329777153 5 8 [(2, 19), (17, 1), (37, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_391643137 : Nat.Prime 391643137 :=
  Repeated53Levels.prime_of_lucas 391643137 5 8 [(2, 19), (3, 2), (83, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

private theorem prime_19477823489 : Nat.Prime 19477823489 :=
  Repeated53Levels.prime_of_lucas 19477823489 3 9 [(2, 19), (97, 1), (383, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 97)
      · exact (by norm_num : Nat.Prime 383))
    (by decide +kernel) (by decide +kernel)

private theorem prime_31491883009 : Nat.Prime 31491883009 :=
  Repeated53Levels.prime_of_lucas 31491883009 13 9 [(2, 20), (3, 2), (47, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_146198757377 : Nat.Prime 146198757377 :=
  Repeated53Levels.prime_of_lucas 146198757377 3 10 [(2, 21), (7, 1), (23, 1), (433, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 433))
    (by decide +kernel) (by decide +kernel)

private theorem prime_161781645313 : Nat.Prime 161781645313 :=
  Repeated53Levels.prime_of_lucas 161781645313 5 10 [(2, 20), (3, 2), (7, 1), (31, 1), (79, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 17, 79, 293, 677, 1291, 805517, 7340033, 23068673, 37224449, 104857601, 136314881, 329777153, 391643137, 19477823489, 31491883009, 146198757377, 161781645313]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 79), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 293), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 677), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1291), by decide, by decide⟩
  · exact ⟨prime_805517, by decide, by decide⟩
  · exact ⟨prime_7340033, by decide, by decide⟩
  · exact ⟨prime_23068673, by decide, by decide⟩
  · exact ⟨prime_37224449, by decide, by decide⟩
  · exact ⟨prime_104857601, by decide, by decide⟩
  · exact ⟨prime_136314881, by decide, by decide⟩
  · exact ⟨prime_329777153, by decide, by decide⟩
  · exact ⟨prime_391643137, by decide, by decide⟩
  · exact ⟨prime_19477823489, by decide, by decide⟩
  · exact ⟨prime_31491883009, by decide, by decide⟩
  · exact ⟨prime_146198757377, by decide, by decide⟩
  · exact ⟨prime_161781645313, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97] : List ℕ),
      n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h unique ordinary (q := 104857601) (p := 17) (r := 3)
      [1291, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*5) 104857601 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 7340033) (p := 7340033) (s := 677) (r := 3)
      [] [677] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*7) 7340033 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 23068673) (p := 23068673) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*11) 23068673 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 136314881) (p := 136314881) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*13) 136314881 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 329777153) (p := 329777153) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*17) 329777153 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 146198757377) (p := 146198757377) (s := 5) (r := 3)
      [] [79, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*23) 146198757377 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 31491883009) (p := 31491883009) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*47) 31491883009 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 37224449) (p := 37224449) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*71) 37224449 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 391643137) (p := 391643137) (r := 293)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*83) 391643137 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 161781645313) (p := 805517) (r := 3)
      [805517] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*93) 161781645313 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 19477823489) (p := 19477823489) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*97) 19477823489 7
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel18
