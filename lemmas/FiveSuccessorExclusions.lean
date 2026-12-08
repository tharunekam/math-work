import Unitary53OddPaths

/-! Five obstructions to the odd part of the exponent of 53 in a unitary perfect
number. The successor-path and Lucas arguments use W154's existing theorems. -/
namespace FiveSuccessorExclusions

open Unitary53OddPaths

private theorem prime_1667 : Nat.Prime 1667 :=
  Repeated53Levels.prime_of_lucas 1667 2 3 [(2, 1), (7, 2), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2029 : Nat.Prime 2029 :=
  Repeated53Levels.prime_of_lucas 2029 2 3 [(2, 2), (3, 1), (13, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2593 : Nat.Prime 2593 :=
  Repeated53Levels.prime_of_lucas 2593 7 3 [(2, 5), (3, 4)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2707 : Nat.Prime 2707 :=
  Repeated53Levels.prime_of_lucas 2707 2 3 [(2, 1), (3, 1), (11, 1), (41, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3881 : Nat.Prime 3881 :=
  Repeated53Levels.prime_of_lucas 3881 13 3 [(2, 3), (5, 1), (97, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8369 : Nat.Prime 8369 :=
  Repeated53Levels.prime_of_lucas 8369 3 4 [(2, 4), (523, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 523))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9419 : Nat.Prime 9419 :=
  Repeated53Levels.prime_of_lucas 9419 2 4 [(2, 1), (17, 1), (277, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 277))
    (by decide +kernel) (by decide +kernel)

private theorem prime_13337 : Nat.Prime 13337 :=
  Repeated53Levels.prime_of_lucas 13337 3 4 [(2, 3), (1667, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1667)
    (by decide +kernel) (by decide +kernel)

private theorem prime_19889 : Nat.Prime 19889 :=
  Repeated53Levels.prime_of_lucas 19889 3 4 [(2, 4), (11, 1), (113, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem prime_38959 : Nat.Prime 38959 :=
  Repeated53Levels.prime_of_lucas 38959 3 4 [(2, 1), (3, 1), (43, 1), (151, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 151))
    (by decide +kernel) (by decide +kernel)

private theorem prime_710483 : Nat.Prime 710483 :=
  Repeated53Levels.prime_of_lucas 710483 2 5 [(2, 1), (137, 1), (2593, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 137)
      · exact prime_2593)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1420967 : Nat.Prime 1420967 :=
  Repeated53Levels.prime_of_lucas 1420967 5 6 [(2, 1), (710483, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_710483)
    (by decide +kernel) (by decide +kernel)

private theorem prime_10201813 : Nat.Prime 10201813 :=
  Repeated53Levels.prime_of_lucas 10201813 2 6 [(2, 2), (3, 1), (419, 1), (2029, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 419)
      · exact prime_2029)
    (by decide +kernel) (by decide +kernel)

private theorem prime_47568291293 : Nat.Prime 47568291293 :=
  Repeated53Levels.prime_of_lucas 47568291293 2 9 [(2, 2), (8369, 1), (1420967, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_8369
      · exact prime_1420967)
    (by decide +kernel) (by decide +kernel)

private theorem prime_95136582587 : Nat.Prime 95136582587 :=
  Repeated53Levels.prime_of_lucas 95136582587 2 10 [(2, 1), (47568291293, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_47568291293)
    (by decide +kernel) (by decide +kernel)

private theorem prime_474073792513 : Nat.Prime 474073792513 :=
  Repeated53Levels.prime_of_lucas 474073792513 7 10 [(2, 24), (3, 1), (9419, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_9419)
    (by decide +kernel) (by decide +kernel)

private theorem prime_881046061057 : Nat.Prime 881046061057 :=
  Repeated53Levels.prime_of_lucas 881046061057 5 10 [(2, 20), (3, 2), (7, 1), (13337, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_13337)
    (by decide +kernel) (by decide +kernel)

private theorem prime_8349429006337 : Nat.Prime 8349429006337 :=
  Repeated53Levels.prime_of_lucas 8349429006337 5 11 [(2, 22), (3, 1), (11, 1), (179, 1), (337, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 179)
      · exact (by norm_num : Nat.Prime 337))
    (by decide +kernel) (by decide +kernel)

private theorem prime_70591344279553 : Nat.Prime 70591344279553 :=
  Repeated53Levels.prime_of_lucas 70591344279553 5 12 [(2, 26), (3, 3), (38959, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_38959)
    (by decide +kernel) (by decide +kernel)

private theorem prime_149327557165057 : Nat.Prime 149327557165057 :=
  Repeated53Levels.prime_of_lucas 149327557165057 10 12 [(2, 27), (3, 1), (137, 1), (2707, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 137)
      · exact prime_2707)
    (by decide +kernel) (by decide +kernel)

private def vertices : List ℕ :=
  [3, 7, 17, 89, 647, 3881, 19889, 10201813, 95136582587, 474073792513, 881046061057, 8349429006337, 70591344279553, 149327557165057]

private theorem ordinary : ∀ p ∈ vertices, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 89), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 647), by decide, by decide⟩
  · exact ⟨prime_3881, by decide, by decide⟩
  · exact ⟨prime_19889, by decide, by decide⟩
  · exact ⟨prime_10201813, by decide, by decide⟩
  · exact ⟨prime_95136582587, by decide, by decide⟩
  · exact ⟨prime_474073792513, by decide, by decide⟩
  · exact ⟨prime_881046061057, by decide, by decide⟩
  · exact ⟨prime_8349429006337, by decide, by decide⟩
  · exact ⟨prime_70591344279553, by decide, by decide⟩
  · exact ⟨prime_149327557165057, by decide, by decide⟩

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

include h unique

theorem excluded_337 :
    n.factorization 53 % (2 * (262144 * 337)) ≠ 262144 * 337 := by
  apply meeting_paths h unique ordinary (q := 8349429006337) (p := 8349429006337) (s := 10201813) (r := 7)
    [] [10201813] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide)
  exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 337) 8349429006337 7
    (by norm_num) (by norm_num) (by decide +kernel)

theorem excluded_9419 :
    n.factorization 53 % (2 * (262144 * 9419)) ≠ 262144 * 9419 := by
  apply square_path h unique ordinary (q := 474073792513) (p := 89) (r := 3)
    [89] (by decide) (by decide) (by decide +kernel) (by decide)
  exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 9419) 474073792513 8
    (by norm_num) (by norm_num) (by decide +kernel)

theorem excluded_13337 :
    n.factorization 53 % (2 * (262144 * 13337)) ≠ 262144 * 13337 := by
  apply square_path h unique ordinary (q := 881046061057) (p := 647) (r := 3)
    [3881, 647] (by decide) (by decide) (by decide +kernel) (by decide)
  exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144 * 13337) 881046061057 8
    (by norm_num) (by norm_num) (by decide +kernel)

theorem excluded_2707 :
    n.factorization 53 % (2 * (16777216 * 2707)) ≠ 16777216 * 2707 := by
  apply square_path h unique ordinary (q := 149327557165057) (p := 19889) (r := 3)
    [19889] (by decide) (by decide) (by decide +kernel) (by decide)
  exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216 * 2707) 149327557165057 9
    (by norm_num) (by norm_num) (by decide +kernel)

theorem excluded_38959 :
    n.factorization 53 % (2 * (16777216 * 38959)) ≠ 16777216 * 38959 := by
  apply square_path h unique ordinary (q := 70591344279553) (p := 17) (r := 3)
    [95136582587, 17] (by decide) (by decide) (by decide +kernel) (by decide)
  exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216 * 38959) 70591344279553 10
    (by norm_num) (by norm_num) (by decide +kernel)

/-- The odd multiplier at dyadic level 18 avoids the listed prime divisors. -/
theorem level18 {t : ℕ} (ht : Odd t) (he : n.factorization 53 = 2 ^ 18 * t) :
    (¬ 337 ∣ t) ∧ (¬ 9419 ∣ t) ∧ (¬ 13337 ∣ t) := by
  obtain ⟨b, hb⟩ := ht
  norm_num at he
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have obstruction := excluded_337 h unique
    omega
  · rintro ⟨u, hu⟩
    have obstruction := excluded_9419 h unique
    omega
  · rintro ⟨u, hu⟩
    have obstruction := excluded_13337 h unique
    omega

/-- The odd multiplier at dyadic level 24 avoids the listed prime divisors. -/
theorem level24 {t : ℕ} (ht : Odd t) (he : n.factorization 53 = 2 ^ 24 * t) :
    (¬ 2707 ∣ t) ∧ (¬ 38959 ∣ t) := by
  obtain ⟨b, hb⟩ := ht
  norm_num at he
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have obstruction := excluded_2707 h unique
    omega
  · rintro ⟨u, hu⟩
    have obstruction := excluded_38959 h unique
    omega

#print axioms level18
#print axioms level24

end FiveSuccessorExclusions
