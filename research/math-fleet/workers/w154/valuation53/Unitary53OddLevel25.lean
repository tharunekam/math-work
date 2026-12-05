import Unitary53OddPaths

/-! Odd-cofactor obstructions at dyadic level 25 of the exponent of 53. -/
namespace Unitary53OddLevel25

open Unitary53OddPaths

private theorem prime_93323 : Nat.Prime 93323 :=
  Repeated53Levels.prime_of_lucas 93323 2 5 [(2, 1), (29, 1), (1609, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 1609))
    (by decide +kernel) (by decide +kernel)

private theorem prime_315593 : Nat.Prime 315593 :=
  Repeated53Levels.prime_of_lucas 315593 3 5 [(2, 3), (103, 1), (383, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 103)
      · exact (by norm_num : Nat.Prime 383))
    (by decide +kernel) (by decide +kernel)

private theorem prime_631187 : Nat.Prime 631187 :=
  Repeated53Levels.prime_of_lucas 631187 2 5 [(2, 1), (315593, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_315593)
    (by decide +kernel) (by decide +kernel)

private theorem prime_32472031 : Nat.Prime 32472031 :=
  Repeated53Levels.prime_of_lucas 32472031 6 7 [(2, 1), (3, 1), (5, 1), (601, 1), (1801, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 601)
      · exact (by norm_num : Nat.Prime 1801))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4593761 : Nat.Prime 4593761 :=
  Repeated53Levels.prime_of_lucas 4593761 6 6 [(2, 5), (5, 1), (28711, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 28711))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9187523 : Nat.Prime 9187523 :=
  Repeated53Levels.prime_of_lucas 9187523 2 6 [(2, 1), (4593761, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_4593761)
    (by decide +kernel) (by decide +kernel)

private theorem prime_183750461 : Nat.Prime 183750461 :=
  Repeated53Levels.prime_of_lucas 183750461 2 7 [(2, 2), (5, 1), (9187523, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_9187523)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2013265921 : Nat.Prime 2013265921 :=
  Repeated53Levels.prime_of_lucas 2013265921 31 8 [(2, 27), (3, 1), (5, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1651787 : Nat.Prime 1651787 :=
  Repeated53Levels.prime_of_lucas 1651787 2 6 [(2, 1), (109, 1), (7577, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact (by norm_num : Nat.Prime 7577))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2071340899 : Nat.Prime 2071340899 :=
  Repeated53Levels.prime_of_lucas 2071340899 3 8 [(2, 1), (3, 1), (11, 1), (19, 1), (1651787, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_1651787)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4142681797 : Nat.Prime 4142681797 :=
  Repeated53Levels.prime_of_lucas 4142681797 2 8 [(2, 2), (3, 1), (11, 1), (19, 1), (1651787, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_1651787)
    (by decide +kernel) (by decide +kernel)

private theorem prime_7717519361 : Nat.Prime 7717519361 :=
  Repeated53Levels.prime_of_lucas 7717519361 3 9 [(2, 26), (5, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_13555990529 : Nat.Prime 13555990529 :=
  Repeated53Levels.prime_of_lucas 13555990529 3 9 [(2, 27), (101, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 101))
    (by decide +kernel) (by decide +kernel)

private theorem prime_29393682433 : Nat.Prime 29393682433 :=
  Repeated53Levels.prime_of_lucas 29393682433 5 9 [(2, 27), (3, 1), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_31876710401 : Nat.Prime 31876710401 :=
  Repeated53Levels.prime_of_lucas 31876710401 3 9 [(2, 26), (5, 2), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_107709726721 : Nat.Prime 107709726721 :=
  Repeated53Levels.prime_of_lucas 107709726721 29 10 [(2, 26), (3, 1), (5, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_134351945729 : Nat.Prime 134351945729 :=
  Repeated53Levels.prime_of_lucas 134351945729 3 10 [(2, 27), (7, 1), (11, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_183676960769 : Nat.Prime 183676960769 :=
  Repeated53Levels.prime_of_lucas 183676960769 3 10 [(2, 26), (7, 1), (17, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_286554849281 : Nat.Prime 286554849281 :=
  Repeated53Levels.prime_of_lucas 286554849281 3 10 [(2, 27), (5, 1), (7, 1), (61, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5102622474241 : Nat.Prime 5102622474241 :=
  Repeated53Levels.prime_of_lucas 5102622474241 11 11 [(2, 26), (3, 1), (5, 1), (37, 1), (137, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6919863402497 : Nat.Prime 6919863402497 :=
  Repeated53Levels.prime_of_lucas 6919863402497 5 11 [(2, 27), (11, 1), (43, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_22548242759681 : Nat.Prime 22548242759681 :=
  Repeated53Levels.prime_of_lucas 22548242759681 6 12 [(2, 26), (5, 1), (11, 1), (41, 1), (149, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 11, 17, 107, 179, 241, 1907, 3433, 93323, 631187, 32472031, 183750461, 2013265921, 2071340899, 4142681797, 7717519361, 13555990529, 29393682433, 31876710401, 107709726721, 134351945729, 183676960769, 286554849281, 5102622474241, 6919863402497, 22548242759681]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 179), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 241), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1907), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 3433), by decide, by decide⟩
  · exact ⟨prime_93323, by decide, by decide⟩
  · exact ⟨prime_631187, by decide, by decide⟩
  · exact ⟨prime_32472031, by decide, by decide⟩
  · exact ⟨prime_183750461, by decide, by decide⟩
  · exact ⟨prime_2013265921, by decide, by decide⟩
  · exact ⟨prime_2071340899, by decide, by decide⟩
  · exact ⟨prime_4142681797, by decide, by decide⟩
  · exact ⟨prime_7717519361, by decide, by decide⟩
  · exact ⟨prime_13555990529, by decide, by decide⟩
  · exact ⟨prime_29393682433, by decide, by decide⟩
  · exact ⟨prime_31876710401, by decide, by decide⟩
  · exact ⟨prime_107709726721, by decide, by decide⟩
  · exact ⟨prime_134351945729, by decide, by decide⟩
  · exact ⟨prime_183676960769, by decide, by decide⟩
  · exact ⟨prime_286554849281, by decide, by decide⟩
  · exact ⟨prime_5102622474241, by decide, by decide⟩
  · exact ⟨prime_6919863402497, by decide, by decide⟩
  · exact ⟨prime_22548242759681, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([3, 11, 13, 37, 61, 73, 95, 101, 107, 109, 115, 119] : List ℕ),
      n.factorization 53 % (2*(33554432*d)) ≠ 33554432*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h unique ordinary (q := 2013265921) (p := 179) (r := 3)
      [32472031, 179] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*3) 2013265921 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 22548242759681) (p := 1907) (r := 3)
      [1907] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*11) 22548242759681 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 134351945729) (p := 134351945729) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*13) 134351945729 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 5102622474241) (p := 241) (r := 11)
      [241] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*37) 5102622474241 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 286554849281) (p := 286554849281) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*61) 286554849281 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 29393682433) (p := 17) (r := 3)
      [3433, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*73) 29393682433 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 31876710401) (p := 31876710401) (s := 93323) (r := 3)
      [] [93323] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*95) 31876710401 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 13555990529) (p := 13555990529) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*101) 13555990529 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 107709726721) (p := 2071340899) (r := 5)
      [4142681797, 2071340899] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*107) 107709726721 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 6919863402497) (p := 631187) (r := 3)
      [631187] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*109) 6919863402497 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 7717519361) (p := 183750461) (r := 3)
      [183750461] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*115) 7717519361 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 183676960769) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*119) 183676960769 8
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel25
