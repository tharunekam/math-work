import Unitary53OddPaths

/-! Odd-cofactor obstructions at dyadic level 28 of the exponent of 53. -/
namespace Unitary53OddLevel28

open Unitary53OddPaths

private theorem prime_33569 : Nat.Prime 33569 :=
  Repeated53Levels.prime_of_lucas 33569 3 4 [(2, 5), (1049, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 1049))
    (by decide +kernel) (by decide +kernel)

private theorem prime_67139 : Nat.Prime 67139 :=
  Repeated53Levels.prime_of_lucas 67139 2 5 [(2, 1), (33569, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_33569)
    (by decide +kernel) (by decide +kernel)

private theorem prime_172999 : Nat.Prime 172999 :=
  Repeated53Levels.prime_of_lucas 172999 6 5 [(2, 1), (3, 2), (7, 1), (1373, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 1373))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2633223997 : Nat.Prime 2633223997 :=
  Repeated53Levels.prime_of_lucas 2633223997 2 8 [(2, 2), (3, 2), (13, 1), (677, 1), (8311, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 677)
      · exact (by norm_num : Nat.Prime 8311))
    (by decide +kernel) (by decide +kernel)

private theorem prime_78383153153 : Nat.Prime 78383153153 :=
  Repeated53Levels.prime_of_lucas 78383153153 3 10 [(2, 30), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_83751862273 : Nat.Prime 83751862273 :=
  Repeated53Levels.prime_of_lucas 83751862273 11 10 [(2, 31), (3, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_108984795137 : Nat.Prime 108984795137 :=
  Repeated53Levels.prime_of_lucas 108984795137 3 10 [(2, 29), (7, 1), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_110595407873 : Nat.Prime 110595407873 :=
  Repeated53Levels.prime_of_lucas 110595407873 3 10 [(2, 30), (103, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem prime_140123308033 : Nat.Prime 140123308033 :=
  Repeated53Levels.prime_of_lucas 140123308033 5 10 [(2, 29), (3, 2), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_194884141057 : Nat.Prime 194884141057 :=
  Repeated53Levels.prime_of_lucas 194884141057 10 10 [(2, 29), (3, 1), (11, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_246423748609 : Nat.Prime 246423748609 :=
  Repeated53Levels.prime_of_lucas 246423748609 7 10 [(2, 29), (3, 3), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_351113576449 : Nat.Prime 351113576449 :=
  Repeated53Levels.prime_of_lucas 351113576449 7 10 [(2, 30), (3, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_402653184001 : Nat.Prime 402653184001 :=
  Repeated53Levels.prime_of_lucas 402653184001 7 10 [(2, 30), (3, 1), (5, 3)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_418759311361 : Nat.Prime 418759311361 :=
  Repeated53Levels.prime_of_lucas 418759311361 7 10 [(2, 31), (3, 1), (5, 1), (13, 1)]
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

private theorem prime_734439407617 : Nat.Prime 734439407617 :=
  Repeated53Levels.prime_of_lucas 734439407617 5 10 [(2, 32), (3, 2), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_800474529793 : Nat.Prime 800474529793 :=
  Repeated53Levels.prime_of_lucas 800474529793 5 10 [(2, 29), (3, 1), (7, 1), (71, 1)]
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

private theorem prime_1350767214593 : Nat.Prime 1350767214593 :=
  Repeated53Levels.prime_of_lucas 1350767214593 3 11 [(2, 31), (17, 1), (37, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1540819517441 : Nat.Prime 1540819517441 :=
  Repeated53Levels.prime_of_lucas 1540819517441 6 11 [(2, 30), (5, 1), (7, 1), (41, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1805496877057 : Nat.Prime 1805496877057 :=
  Repeated53Levels.prime_of_lucas 1805496877057 7 11 [(2, 29), (3, 1), (19, 1), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6643777536001 : Nat.Prime 6643777536001 :=
  Repeated53Levels.prime_of_lucas 6643777536001 13 11 [(2, 29), (3, 2), (5, 3), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 13, 17, 23, 71, 89, 107, 197, 293, 307, 499, 577, 1171, 67139, 172999, 2633223997, 78383153153, 83751862273, 108984795137, 110595407873, 140123308033, 194884141057, 246423748609, 351113576449, 402653184001, 418759311361, 734439407617, 800474529793, 1350767214593, 1540819517441, 1805496877057, 6643777536001]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 89), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 197), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 293), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 307), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 499), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 577), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1171), by decide, by decide⟩
  · exact ⟨prime_67139, by decide, by decide⟩
  · exact ⟨prime_172999, by decide, by decide⟩
  · exact ⟨prime_2633223997, by decide, by decide⟩
  · exact ⟨prime_78383153153, by decide, by decide⟩
  · exact ⟨prime_83751862273, by decide, by decide⟩
  · exact ⟨prime_108984795137, by decide, by decide⟩
  · exact ⟨prime_110595407873, by decide, by decide⟩
  · exact ⟨prime_140123308033, by decide, by decide⟩
  · exact ⟨prime_194884141057, by decide, by decide⟩
  · exact ⟨prime_246423748609, by decide, by decide⟩
  · exact ⟨prime_351113576449, by decide, by decide⟩
  · exact ⟨prime_402653184001, by decide, by decide⟩
  · exact ⟨prime_418759311361, by decide, by decide⟩
  · exact ⟨prime_734439407617, by decide, by decide⟩
  · exact ⟨prime_800474529793, by decide, by decide⟩
  · exact ⟨prime_1350767214593, by decide, by decide⟩
  · exact ⟨prime_1540819517441, by decide, by decide⟩
  · exact ⟨prime_1805496877057, by decide, by decide⟩
  · exact ⟨prime_6643777536001, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([7, 9, 11, 15, 19, 29, 37, 39, 41, 59, 65, 71, 73, 103, 109, 125] : List ℕ),
      n.factorization 53 % (2*(268435456*d)) ≠ 268435456*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h unique ordinary (q := 108984795137) (p := 108984795137) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*7) 108984795137 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 246423748609) (p := 246423748609) (r := 13)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*9) 246423748609 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 194884141057) (p := 293) (r := 7)
      [1171, 293] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*11) 194884141057 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 402653184001) (p := 402653184001) (r := 23)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*15) 402653184001 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 734439407617) (p := 734439407617) (s := 307) (r := 7)
      [] [307] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*19) 734439407617 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 140123308033) (p := 172999) (r := 5)
      [172999] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*29) 140123308033 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1350767214593) (p := 1350767214593) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*37) 1350767214593 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 83751862273) (p := 71) (r := 3)
      [71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*39) 83751862273 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1540819517441) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*41) 1540819517441 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1805496877057) (p := 1805496877057) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*59) 1805496877057 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 418759311361) (p := 577) (r := 17)
      [577] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*65) 418759311361 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 800474529793) (p := 67139) (r := 3)
      [67139] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*71) 800474529793 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 78383153153) (p := 89) (r := 3)
      [89] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*73) 78383153153 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 110595407873) (p := 499) (r := 5)
      [2633223997, 499] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*103) 110595407873 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 351113576449) (p := 351113576449) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*109) 351113576449 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 6643777536001) (p := 197) (r := 3)
      [197] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*125) 6643777536001 9
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel28
