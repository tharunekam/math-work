import Unitary53OddPaths

/-! Odd-cofactor obstructions at dyadic level 27 of the exponent of 53. -/
namespace Unitary53OddLevel27

open Unitary53OddPaths

private theorem prime_3489660929 : Nat.Prime 3489660929 :=
  Repeated53Levels.prime_of_lucas 3489660929 3 8 [(2, 28), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12348030977 : Nat.Prime 12348030977 :=
  Repeated53Levels.prime_of_lucas 12348030977 5 9 [(2, 29), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_302795194369 : Nat.Prime 302795194369 :=
  Repeated53Levels.prime_of_lucas 302795194369 11 10 [(2, 31), (3, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1802544087041 : Nat.Prime 1802544087041 :=
  Repeated53Levels.prime_of_lucas 1802544087041 6 11 [(2, 28), (5, 1), (17, 1), (79, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_67332470734849 : Nat.Prime 67332470734849 :=
  Repeated53Levels.prime_of_lucas 67332470734849 7 12 [(2, 28), (3, 1), (11, 2), (691, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 691))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 113, 3489660929, 12348030977, 302795194369, 1802544087041, 67332470734849]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 113), by decide, by decide⟩
  · exact ⟨prime_3489660929, by decide, by decide⟩
  · exact ⟨prime_12348030977, by decide, by decide⟩
  · exact ⟨prime_302795194369, by decide, by decide⟩
  · exact ⟨prime_1802544087041, by decide, by decide⟩
  · exact ⟨prime_67332470734849, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([3, 5, 13, 23, 121] : List ℕ),
      n.factorization 53 % (2*(134217728*d)) ≠ 134217728*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · apply meeting_paths h unique ordinary (q := 302795194369) (p := 5) (s := 113) (r := 3)
      [5] [113] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*3) 302795194369 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1802544087041) (p := 1802544087041) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*5) 1802544087041 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 3489660929) (p := 3489660929) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*13) 3489660929 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 12348030977) (p := 12348030977) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*23) 12348030977 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 67332470734849) (p := 67332470734849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*121) 67332470734849 9
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel27
