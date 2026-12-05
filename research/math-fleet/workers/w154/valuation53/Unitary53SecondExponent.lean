import UnitaryOrdinaryPaths
import Unitary53TwoRepeated

/-! Restrictions on the second repeated exponent when v₂(v₅₃(n)) = 23. -/
namespace Unitary53SecondExponent

private theorem prime_35747 : Nat.Prime 35747 :=
  Repeated53Levels.prime_of_lucas 35747 2 4 [(2, 1), (61, 1), (293, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 293))
    (by decide +kernel) (by decide +kernel)

private theorem prime_39937 : Nat.Prime 39937 :=
  Repeated53Levels.prime_of_lucas 39937 5 4 [(2, 10), (3, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_47309 : Nat.Prime 47309 :=
  Repeated53Levels.prime_of_lucas 47309 2 4 [(2, 2), (11827, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11827))
    (by decide +kernel) (by decide +kernel)

private theorem prime_65537 : Nat.Prime 65537 :=
  Repeated53Levels.prime_of_lucas 65537 3 5 [(2, 16)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      · exact (by norm_num : Nat.Prime 2))
    (by decide +kernel) (by decide +kernel)

private theorem prime_120193 : Nat.Prime 120193 :=
  Repeated53Levels.prime_of_lucas 120193 5 5 [(2, 7), (3, 1), (313, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 313))
    (by decide +kernel) (by decide +kernel)

private theorem prime_473089 : Nat.Prime 473089 :=
  Repeated53Levels.prime_of_lucas 473089 29 5 [(2, 11), (3, 1), (7, 1), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_557057 : Nat.Prime 557057 :=
  Repeated53Levels.prime_of_lucas 557057 3 5 [(2, 15), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_786433 : Nat.Prime 786433 :=
  Repeated53Levels.prime_of_lucas 786433 10 5 [(2, 18), (3, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_946177 : Nat.Prime 946177 :=
  Repeated53Levels.prime_of_lucas 946177 5 5 [(2, 12), (3, 1), (7, 1), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1892353 : Nat.Prime 1892353 :=
  Repeated53Levels.prime_of_lucas 1892353 13 6 [(2, 13), (3, 1), (7, 1), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_499580929 : Nat.Prime 499580929 :=
  Repeated53Levels.prime_of_lucas 499580929 29 8 [(2, 16), (3, 2), (7, 1), (11, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_72733 : Nat.Prime 72733 :=
  Repeated53Levels.prime_of_lucas 72733 2 5 [(2, 2), (3, 1), (11, 1), (19, 1), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3798408193 : Nat.Prime 3798408193 :=
  Repeated53Levels.prime_of_lucas 3798408193 10 8 [(2, 10), (3, 1), (17, 1), (72733, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_72733)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2229793 : Nat.Prime 2229793 :=
  Repeated53Levels.prime_of_lucas 2229793 5 6 [(2, 5), (3, 1), (23227, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23227))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2722791313129 : Nat.Prime 2722791313129 :=
  Repeated53Levels.prime_of_lucas 2722791313129 7 11 [(2, 3), (3, 1), (83, 1), (613, 1), (2229793, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 83)
      · exact (by norm_num : Nat.Prime 613)
      · exact prime_2229793)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5328656737 : Nat.Prime 5328656737 :=
  Repeated53Levels.prime_of_lucas 5328656737 7 9 [(2, 5), (3, 1), (13, 1), (29, 2), (5077, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 5077))
    (by decide +kernel) (by decide +kernel)

private theorem prime_76753971639749 : Nat.Prime 76753971639749 :=
  Repeated53Levels.prime_of_lucas 76753971639749 2 12 [(2, 2), (13, 1), (277, 1), (5328656737, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 277)
      · exact prime_5328656737)
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 11, 17, 19, 23, 43, 107, 113, 227, 257, 263, 577, 1051, 3163, 35747, 39937, 47309, 65537, 120193, 473089, 557057, 786433, 946177, 1892353, 499580929, 3798408193, 2722791313129, 76753971639749]

private theorem admissible : ∀ p ∈ ordinaryPrimes,
    p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ≠ 970157363036161 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 19), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 43), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 113), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 227), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 257), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 263), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 577), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1051), by decide, by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 3163), by decide, by decide, by decide⟩
  · exact ⟨prime_35747, by decide, by decide, by decide⟩
  · exact ⟨prime_39937, by decide, by decide, by decide⟩
  · exact ⟨prime_47309, by decide, by decide, by decide⟩
  · exact ⟨prime_65537, by decide, by decide, by decide⟩
  · exact ⟨prime_120193, by decide, by decide, by decide⟩
  · exact ⟨prime_473089, by decide, by decide, by decide⟩
  · exact ⟨prime_557057, by decide, by decide, by decide⟩
  · exact ⟨prime_786433, by decide, by decide, by decide⟩
  · exact ⟨prime_946177, by decide, by decide, by decide⟩
  · exact ⟨prime_1892353, by decide, by decide, by decide⟩
  · exact ⟨prime_499580929, by decide, by decide, by decide⟩
  · exact ⟨prime_3798408193, by decide, by decide, by decide⟩
  · exact ⟨prime_2722791313129, by decide, by decide, by decide⟩
  · exact ⟨prime_76753971639749, by decide, by decide, by decide⟩

/-- All thirteen excluded dyadic valuations of the second exponent. -/
theorem secondary_levels {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qn : 970157363036161 ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161) :
    ∀ j ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16] : List ℕ),
      n.factorization 970157363036161 % (2*2^j) ≠ 2^j := by
  have ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ ¬ p^2 ∣ n := by
    intro p hp
    obtain ⟨prime, p2, p53, pq⟩ := admissible p hp
    exact ⟨prime, p2, fun sq => pq ((cover p prime p2 sq).resolve_left p53)⟩
  intro j hj level
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have forced : 76753971639749 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_76753971639749 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^1) 76753971639749 1
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.square h ordinary (p := 76753971639749) (r := 5)
      [] (by decide) (by decide) forced (by decide +kernel) (by decide)
  · have forced : 2722791313129 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_2722791313129 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^2) 2722791313129 1
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.square h ordinary (p := 17) (r := 3)
      [17] (by decide) (by decide) forced (by decide +kernel) (by decide)
  · have forced : 17 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn (by norm_num : Nat.Prime 17) (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^3) 17 1
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.square h ordinary (p := 17) (r := 3)
      [] (by decide) (by decide) forced (by decide +kernel) (by decide)
  · have forced : 577 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn (by norm_num : Nat.Prime 577) (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^4) 577 2
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.square h ordinary (p := 577) (r := 17)
      [] (by decide) (by decide) forced (by decide +kernel) (by decide)
  · have forced : 120193 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_120193 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^5) 120193 2
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.collision h ordinary (p := 120193) (s := 113) (r := 19)
      [] [3163, 113] (by decide) (by decide) forced
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have forced : 257 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn (by norm_num : Nat.Prime 257) (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^6) 257 2
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.collision h ordinary (p := 257) (s := 11) (r := 3)
      [] [43, 11] (by decide) (by decide) forced
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have forced : 39937 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_39937 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^8) 39937 3
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.collision h ordinary (p := 263) (s := 11) (r := 3)
      [1051, 263] [1051, 263, 11] (by decide) (by decide) forced
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have forced : 3798408193 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_3798408193 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^9) 3798408193 3
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.square h ordinary (p := 107) (r := 3)
      [107] (by decide) (by decide) forced (by decide +kernel) (by decide)
  · have forced : 1892353 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_1892353 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^12) 1892353 4
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.collision h ordinary (p := 473089) (s := 47309) (r := 5)
      [946177, 473089] [946177, 473089, 47309] (by decide) (by decide) forced
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have forced : 557057 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_557057 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^13) 557057 4
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.collision h ordinary (p := 557057) (s := 227) (r := 3)
      [] [227] (by decide) (by decide) forced
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have forced : 65537 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_65537 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^14) 65537 4
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.square h ordinary (p := 65537) (r := 3)
      [] (by decide) (by decide) forced (by decide +kernel) (by decide)
  · have forced : 499580929 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_499580929 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^15) 499580929 4
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.collision h ordinary (p := 5) (s := 23) (r := 3)
      [5] [23] (by decide) (by decide) forced
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have forced : 786433 ∣ n := by
      apply UnitaryOrdinaryPaths.seed h Unitary53Level23.seed_prime qn prime_786433 (by decide) level
      exact Repeated53Levels.dvd_pow_add_one_of_powMod 970157363036161 (2^16) 786433 5
        (by norm_num) (by norm_num) (by decide +kernel)
    exact UnitaryOrdinaryPaths.square h ordinary (p := 35747) (r := 3)
      [35747] (by decide) (by decide) forced (by decide +kernel) (by decide)

/-- At level 23 the second repeated prime has exponent divisible by 128. -/
theorem second_exponent_multiple_128 {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : n.factorization 53 % 16777216 = 8388608)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = r) :
    r = 970157363036161 ∧ 970157363036161^2 ∣ n ∧ 128 ∣ n.factorization 970157363036161 := by
  obtain ⟨ident, sq, even⟩ := Unitary53TwoRepeated.second_prime_at_twenty_three h level cover
  subst r
  have excludes := secondary_levels h (Unitary53Level23.seed_dvd_of_level h level) cover
  refine ⟨rfl, sq, ?_⟩
  have h1 : n.factorization 970157363036161 % 4 ≠ 2 := excludes 1 (by decide)
  have h2 : n.factorization 970157363036161 % 8 ≠ 4 := excludes 2 (by decide)
  have h3 : n.factorization 970157363036161 % 16 ≠ 8 := excludes 3 (by decide)
  have h4 : n.factorization 970157363036161 % 32 ≠ 16 := excludes 4 (by decide)
  have h5 : n.factorization 970157363036161 % 64 ≠ 32 := excludes 5 (by decide)
  have h6 : n.factorization 970157363036161 % 128 ≠ 64 := excludes 6 (by decide)
  clear * - even h1 h2 h3 h4 h5 h6
  omega

end Unitary53SecondExponent
