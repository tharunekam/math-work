import SharpPrimes

namespace Sierpinski.SharpLower

private theorem exclude0_4 (a b : ℕ) (ha : a ∣ 235303416109945) (hb : b ∣ 235303416109945) : ¬ 4 ∣ a+b := by
  let factors : List ℕ := [5,47060683221989]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime5,prime47060683221989⟩
  have full : factors.prod = 235303416109945 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 4 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_9 (a b : ℕ) (ha : a ∣ 235303416109946) (hb : b ∣ 235303416109946) : ¬ 9 ∣ a+b := by
  let factors : List ℕ := [2,117651708054973]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime117651708054973⟩
  have full : factors.prod = 235303416109946 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 9 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_14 (a b : ℕ) (ha : a ∣ 235303416109947) (hb : b ∣ 235303416109947) : ¬ 14 ∣ a+b := by
  let factors : List ℕ := [3,29,2704636966781]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime3,prime29,prime2704636966781⟩
  have full : factors.prod = 235303416109947 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 14 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_19 (a b : ℕ) (ha : a ∣ 235303416109948) (hb : b ∣ 235303416109948) : ¬ 19 ∣ a+b := by
  let factors : List ℕ := [2,2,197947,297179821]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime197947,prime297179821⟩
  have full : factors.prod = 235303416109948 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 19 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_24 (a b : ℕ) (ha : a ∣ 235303416109949) (hb : b ∣ 235303416109949) : ¬ 24 ∣ a+b := by
  let factors : List ℕ := [11,35983,594481273]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime11,prime35983,prime594481273⟩
  have full : factors.prod = 235303416109949 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 24 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_29 (a b : ℕ) (ha : a ∣ 235303416109950) (hb : b ∣ 235303416109950) : ¬ 29 ∣ a+b := by
  let factors : List ℕ := [2,3,5,5,1568689440733]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime5,prime5,prime1568689440733⟩
  have full : factors.prod = 235303416109950 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 29 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_34 (a b : ℕ) (ha : a ∣ 235303416109951) (hb : b ∣ 235303416109951) : ¬ 34 ∣ a+b := by
  let factors : List ℕ := [7,59,164023,3473549]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime7,prime59,prime164023,prime3473549⟩
  have full : factors.prod = 235303416109951 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 34 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_39 (a b : ℕ) (ha : a ∣ 235303416109952) (hb : b ∣ 235303416109952) : ¬ 39 ∣ a+b := by
  let factors : List ℕ := [2,2,2,2,2,2,2,1838307938359]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime1838307938359⟩
  have full : factors.prod = 235303416109952 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 39 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_44 (a b : ℕ) (ha : a ∣ 235303416109953) (hb : b ∣ 235303416109953) : ¬ 44 ∣ a+b := by
  let factors : List ℕ := [3,3,89,251,1170366803]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime3,prime3,prime89,prime251,prime1170366803⟩
  have full : factors.prod = 235303416109953 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 44 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_49 (a b : ℕ) (ha : a ∣ 235303416109954) (hb : b ∣ 235303416109954) : ¬ 49 ∣ a+b := by
  let factors : List ℕ := [2,107,1099548673411]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime107,prime1099548673411⟩
  have full : factors.prod = 235303416109954 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 49 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_54 (a b : ℕ) (ha : a ∣ 235303416109955) (hb : b ∣ 235303416109955) : ¬ 54 ∣ a+b := by
  let factors : List ℕ := [5,12437,49033,77171]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime5,prime12437,prime49033,prime77171⟩
  have full : factors.prod = 235303416109955 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 54 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_59 (a b : ℕ) (ha : a ∣ 235303416109956) (hb : b ∣ 235303416109956) : ¬ 59 ∣ a+b := by
  let factors : List ℕ := [2,2,3,19608618009163]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime3,prime19608618009163⟩
  have full : factors.prod = 235303416109956 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 59 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude0_64 (a b : ℕ) (ha : a ∣ 235303416109957) (hb : b ∣ 235303416109957) : ¬ 64 ∣ a+b := by
  let factors : List ℕ := [13,71,254933278559]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime13,prime71,prime254933278559⟩
  have full : factors.prod = 235303416109957 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 64 ∣ a+b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

theorem first_gap_minimum (x a b : ℕ) (low : 1176517080549721 < 5*x) (ha : a ∣ x) (hb : b ∣ x)
    (weighted : (5*x-1176517080549721) ∣ a+b) : 69 ≤ 5*x-1176517080549721 := by
  by_contra h
  have options : x = 235303416109945 ∨ x = 235303416109946 ∨ x = 235303416109947 ∨ x = 235303416109948 ∨ x = 235303416109949 ∨ x = 235303416109950 ∨ x = 235303416109951 ∨ x = 235303416109952 ∨ x = 235303416109953 ∨ x = 235303416109954 ∨ x = 235303416109955 ∨ x = 235303416109956 ∨ x = 235303416109957 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude0_4 a b ha hb weighted
  · exact exclude0_9 a b ha hb weighted
  · exact exclude0_14 a b ha hb weighted
  · exact exclude0_19 a b ha hb weighted
  · exact exclude0_24 a b ha hb weighted
  · exact exclude0_29 a b ha hb weighted
  · exact exclude0_34 a b ha hb weighted
  · exact exclude0_39 a b ha hb weighted
  · exact exclude0_44 a b ha hb weighted
  · exact exclude0_49 a b ha hb weighted
  · exact exclude0_54 a b ha hb weighted
  · exact exclude0_59 a b ha hb weighted
  · exact exclude0_64 a b ha hb weighted

private theorem exclude1_4 (a b : ℕ) (ha : a ∣ 7242145254001477) (hb : b ∣ 7242145254001477) : ¬ 4 ∣ a+b ∧ ¬ 4 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [7242145254001477]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact prime7242145254001477
  have full : factors.prod = 7242145254001477 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 4 ∣ a+b ∧ ¬ 4 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude1_9 (a b : ℕ) (ha : a ∣ 7242145254001478) (hb : b ∣ 7242145254001478) : ¬ 9 ∣ a+b ∧ ¬ 9 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [2,3621072627000739]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3621072627000739⟩
  have full : factors.prod = 7242145254001478 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 9 ∣ a+b ∧ ¬ 9 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude1_14 (a b : ℕ) (ha : a ∣ 7242145254001479) (hb : b ∣ 7242145254001479) : ¬ 14 ∣ a+b ∧ ¬ 14 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [3,2414048418000493]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime3,prime2414048418000493⟩
  have full : factors.prod = 7242145254001479 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 14 ∣ a+b ∧ ¬ 14 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude1_19 (a b : ℕ) (ha : a ∣ 7242145254001480) (hb : b ∣ 7242145254001480) : ¬ 19 ∣ a+b ∧ ¬ 19 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [2,2,2,5,23,7871897015219]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime2,prime5,prime23,prime7871897015219⟩
  have full : factors.prod = 7242145254001480 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 19 ∣ a+b ∧ ¬ 19 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude1_24 (a b : ℕ) (ha : a ∣ 7242145254001481) (hb : b ∣ 7242145254001481) : ¬ 24 ∣ a+b ∧ ¬ 24 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [73,809,2389,51330997]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime73,prime809,prime2389,prime51330997⟩
  have full : factors.prod = 7242145254001481 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 24 ∣ a+b ∧ ¬ 24 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude1_29 (a b : ℕ) (ha : a ∣ 7242145254001482) (hb : b ∣ 7242145254001482) : ¬ 29 ∣ a+b ∧ ¬ 29 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [2,3,11,109729473545477]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime3,prime11,prime109729473545477⟩
  have full : factors.prod = 7242145254001482 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 29 ∣ a+b ∧ ¬ 29 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude1_34 (a b : ℕ) (ha : a ∣ 7242145254001483) (hb : b ∣ 7242145254001483) : ¬ 34 ∣ a+b ∧ ¬ 34 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [7,1034592179143069]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime7,prime1034592179143069⟩
  have full : factors.prod = 7242145254001483 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 34 ∣ a+b ∧ ¬ 34 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude1_39 (a b : ℕ) (ha : a ∣ 7242145254001484) (hb : b ∣ 7242145254001484) : ¬ 39 ∣ a+b ∧ ¬ 39 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [2,2,79,32059,714875111]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime2,prime79,prime32059,prime714875111⟩
  have full : factors.prod = 7242145254001484 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 39 ∣ a+b ∧ ¬ 39 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude1_44 (a b : ℕ) (ha : a ∣ 7242145254001485) (hb : b ∣ 7242145254001485) : ¬ 44 ∣ a+b ∧ ¬ 44 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [3,3,3,3,3,5,5960613377779]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime3,prime3,prime3,prime3,prime3,prime5,prime5960613377779⟩
  have full : factors.prod = 7242145254001485 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 44 ∣ a+b ∧ ¬ 44 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

private theorem exclude1_49 (a b : ℕ) (ha : a ∣ 7242145254001486) (hb : b ∣ 7242145254001486) : ¬ 49 ∣ a+b ∧ ¬ 49 ∣ a+36210726270007381*b := by
  let factors : List ℕ := [2,1433633,2525801671]
  have primes : ∀ t ∈ factors, t.Prime := by
    dsimp only [factors]
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨prime2,prime1433633,prime2525801671⟩
  have full : factors.prod = 7242145254001486 := by decide +kernel
  have check : ∀ a ∈ possibleDivisors factors, ∀ b ∈ possibleDivisors factors, ¬ 49 ∣ a+b ∧ ¬ 49 ∣ a+36210726270007381*b := by
    decide +kernel
  exact check a (divisor_in_table factors primes full (by decide) ha) b
    (divisor_in_table factors primes full (by decide) hb)

theorem either_gap_minimum (x a b : ℕ) (low : 36210726270007381 < 5*x) (ha : a ∣ x) (hb : b ∣ x)
    (weighted : (5*x-36210726270007381) ∣ a+b ∨ (5*x-36210726270007381) ∣ a+36210726270007381*b) : 54 ≤ 5*x-36210726270007381 := by
  by_contra h
  have options : x = 7242145254001477 ∨ x = 7242145254001478 ∨ x = 7242145254001479 ∨ x = 7242145254001480 ∨ x = 7242145254001481 ∨ x = 7242145254001482 ∨ x = 7242145254001483 ∨ x = 7242145254001484 ∨ x = 7242145254001485 ∨ x = 7242145254001486 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨no1,no2⟩ := exclude1_4 a b ha hb
    exact weighted.elim no1 no2
  · obtain ⟨no1,no2⟩ := exclude1_9 a b ha hb
    exact weighted.elim no1 no2
  · obtain ⟨no1,no2⟩ := exclude1_14 a b ha hb
    exact weighted.elim no1 no2
  · obtain ⟨no1,no2⟩ := exclude1_19 a b ha hb
    exact weighted.elim no1 no2
  · obtain ⟨no1,no2⟩ := exclude1_24 a b ha hb
    exact weighted.elim no1 no2
  · obtain ⟨no1,no2⟩ := exclude1_29 a b ha hb
    exact weighted.elim no1 no2
  · obtain ⟨no1,no2⟩ := exclude1_34 a b ha hb
    exact weighted.elim no1 no2
  · obtain ⟨no1,no2⟩ := exclude1_39 a b ha hb
    exact weighted.elim no1 no2
  · obtain ⟨no1,no2⟩ := exclude1_44 a b ha hb
    exact weighted.elim no1 no2
  · obtain ⟨no1,no2⟩ := exclude1_49 a b ha hb
    exact weighted.elim no1 no2

end Sierpinski.SharpLower
#print axioms Sierpinski.SharpLower.first_gap_minimum
#print axioms Sierpinski.SharpLower.either_gap_minimum
