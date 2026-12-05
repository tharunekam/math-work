import Unitary53Seed23

/-! An odd exponent at the level-23 seed forces repetitions in two disjoint
sets of odd primes. -/
namespace Unitary53TwoRepeated

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf odd_dvd single_dvd)

private theorem prime_50266033 : Nat.Prime 50266033 :=
  Repeated53Levels.prime_of_lucas 50266033 5 7 [(2,4), (3,1), (107,1), (9787,1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

private theorem prime_201064133 : Nat.Prime 201064133 :=
  Repeated53Levels.prime_of_lucas 201064133 2 7 [(2,2), (50266033,1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, prime_50266033, by simp⟩)
    (by decide +kernel) (by decide +kernel)

private theorem successor {n p x : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (pn : p ∣ n) (simple : ¬p^2 ∣ n) (cop : Nat.Coprime x 2) (factor : x ∣ 1+p) : x ∣ n := by
  have hn := h.2.ne'
  have pos := (hp.dvd_iff_one_le_factorization hn).mp pn
  have small : ¬ 2 ≤ n.factorization p := fun le => simple ((hp.pow_dvd_iff_le_factorization hn).mpr le)
  have form := single_dvd h (mem_pf hn hp pn)
  rw [show n.factorization p = 1 by omega, pow_one] at form
  exact odd_dvd cop (factor.trans form)

/-- The two prime factors of the seed's successor force two disjoint sets of repetitions. -/
theorem two_paths {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (p7333 : 7333 ∣ n)
    (p201 : 201064133 ∣ n) :
    (7333^2 ∣ n ∨ 193^2 ∣ n ∨ 97^2 ∣ n ∨ 7^2 ∣ n) ∧
    (201064133^2 ∣ n ∨ 17^2 ∣ n ∨ 3^2 ∣ n) := by
  constructor
  · by_cases s7333 : 7333^2 ∣ n
    · exact Or.inl s7333
    right
    by_cases s193 : 193^2 ∣ n
    · exact Or.inl s193
    right
    have p193 : 193 ∣ n := successor h (by norm_num) p7333 s7333 (by decide) (by decide)
    by_cases s97 : 97^2 ∣ n
    · exact Or.inl s97
    right
    have p97 : 97 ∣ n := successor h (by norm_num) p193 s193 (by decide) (by decide)
    exact successor h (by norm_num) p97 s97 (by decide) (by decide)
  · by_cases s201 : 201064133^2 ∣ n
    · exact Or.inl s201
    right
    by_cases s17 : 17^2 ∣ n
    · exact Or.inl s17
    right
    have p17 : 17 ∣ n := successor h prime_201064133 p201 s201 (by decide) (by decide)
    exact successor h (by norm_num) p17 s17 (by decide) (by decide)

private theorem incompatible {n r : ℕ}
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = r)
    (first : 7333^2 ∣ n ∨ 193^2 ∣ n ∨ 97^2 ∣ n ∨ 7^2 ∣ n)
    (second : 201064133^2 ∣ n ∨ 17^2 ∣ n ∨ 3^2 ∣ n) : False := by
  have identify {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 53) (d : p^2 ∣ n) : r = p :=
    ((cover p hp p2 d).resolve_left pz).symm
  have inside : r ∈ ([7333,193,97,7] : List ℕ) := by
    rcases first with d | d | d | d
    · rw [identify (p := 7333) (by norm_num) (by decide) (by decide) d]; decide
    · rw [identify (p := 193) (by norm_num) (by decide) (by decide) d]; decide
    · rw [identify (p := 97) (by norm_num) (by decide) (by decide) d]; decide
    · rw [identify (p := 7) (by norm_num) (by decide) (by decide) d]; decide
  rcases second with d | d | d
  · rw [identify (p := 201064133) prime_201064133 (by decide) (by decide) d] at inside
    exact (by decide : 201064133 ∉ ([7333,193,97,7] : List ℕ)) inside
  · rw [identify (p := 17) (by norm_num) (by decide) (by decide) d] at inside
    exact (by decide : 17 ∉ ([7333,193,97,7] : List ℕ)) inside
  · rw [identify (p := 3) (by norm_num) (by decide) (by decide) d] at inside
    exact (by decide : 3 ∉ ([7333,193,97,7] : List ℕ)) inside

/-- At level 23, any cover of the repeated odd primes by 53 and r forces r to
be the seed, with positive even exponent. -/
theorem second_prime_at_twenty_three {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (level : n.factorization 53 % 16777216 = 8388608)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = r) :
    r = 970157363036161 ∧ 970157363036161^2 ∣ n ∧ 2 ∣ n.factorization 970157363036161 := by
  have qn := Unitary53Level23.seed_dvd_of_level h level
  have qp := Unitary53Level23.seed_prime
  have hn := h.2.ne'
  have evenExp : 2 ∣ n.factorization 970157363036161 := by
    by_contra uneven
    have odd : Odd (n.factorization 970157363036161) := ⟨n.factorization 970157363036161 / 2, by omega⟩
    have adds : 1 + 970157363036161 ∣ 1 + 970157363036161 ^ n.factorization 970157363036161 := by
      simpa only [one_pow, Nat.add_comm 1] using Odd.nat_add_dvd_pow_add_pow 970157363036161 1 odd
    have form := adds.trans (single_dvd h (mem_pf hn qp qn))
    have p7333 : 7333 ∣ n := odd_dvd (by decide) ((by decide : 7333 ∣ 1+970157363036161).trans form)
    have p201 : 201064133 ∣ n := odd_dvd (by decide) ((by decide : 201064133 ∣ 1+970157363036161).trans form)
    obtain ⟨left, right⟩ := two_paths h p7333 p201
    exact incompatible cover left right
  have pos := (qp.dvd_iff_one_le_factorization hn).mp qn
  have sq : 970157363036161^2 ∣ n := (qp.pow_dvd_iff_le_factorization hn).mpr (by omega)
  exact ⟨((cover _ qp (by decide) sq).resolve_left (by decide)).symm, sq, evenExp⟩

end Unitary53TwoRepeated
