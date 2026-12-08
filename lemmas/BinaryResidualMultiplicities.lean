import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
import Repeated53Levels

namespace BinaryResidualMultiplicities

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd pair_dvd)

private abbrev Supported (n : ℕ) (S : ℕ → Prop) := ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q
private abbrev C (n q : ℕ) := 1 + q ^ n.factorization q

private theorem simple {n q : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (mem : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q) :
    n.factorization q = 1 := by
  have pr := Nat.prime_of_mem_primeFactors mem
  have pos := (pr.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors mem)
  by_contra ne
  exact qz (only q pr q2 ((pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))

private theorem source {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (dm : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (seed : q ∣ 2^(2*d)+1) : q ∈ n.primeFactors := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have positive : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have hf : n.factorization 2 = (2*d)*u := by
    rw [hb, eq, Nat.mul_assoc]
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by
    rw [hb]
    omega)
  have value := single_dvd h (mem_pf h.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at value
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  exact mem_pf h.2.ne' pq (odd_dvd ((Nat.coprime_primes pq Nat.prime_two).mpr q2)
    ((seed.trans lift).trans value))

private theorem edge {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (divisor : r ∣ q+1) : r ∣ C n q := by
  simpa only [C, simple h only qm q2 qz, pow_one, Nat.add_comm 1] using divisor

private theorem collide {n q s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (sm : s ∈ n.primeFactors) (qs : q ≠ s) (pr : r.Prime)
    (r2 : r ≠ 2) (left : r ∣ C n q) (right : r ∣ C n s) : r^2 ∣ n := by
  apply odd_dvd (((Nat.coprime_primes pr Nat.prime_two).mpr r2).pow_left 2)
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm sm qs)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private abbrev exceptional (r : ℕ) : Prop := r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97

private theorem excludes_of_seed {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (pq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (ordinary : ¬ exceptional q)
    (res : 3 ∣ q+1) (seed : q ∣ 2^(2*d)+1) : ¬ d ∣ m := by
  intro hd
  have mq := source h hb om hd pq q2 seed
  have m5 : 5 ∈ n.primeFactors :=
    source (d := 1) h hb om (one_dvd m) (by norm_num : Nat.Prime 5) (by decide) (by decide)
  have sqr : 3^2 ∣ n := collide h mq m5 q5 Nat.prime_three (by decide)
    (edge h only mq q2 ordinary res)
    (edge h only m5 (by decide) (by decide : ¬ exceptional 5) (by decide))
  exact (by decide : ¬ exceptional 3) (only 3 Nat.prime_three (by decide) sqr)

private theorem prime28238597 : Nat.Prime 28238597 :=
  Repeated53Levels.prime_of_lucas 28238597 2 7 [(2, 2), (2657, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 2657))
    (by decide +kernel) (by decide +kernel)

private theorem prime365782930109 : Nat.Prime 365782930109 :=
  Repeated53Levels.prime_of_lucas 365782930109 3 10 [(2, 2), (2657, 1), (3761, 1), (9151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 2657)
      · exact (by norm_num : Nat.Prime 3761)
      · exact (by norm_num : Nat.Prime 9151))
    (by decide +kernel) (by decide +kernel)

private theorem prime10579701800741 : Nat.Prime 10579701800741 :=
  Repeated53Levels.prime_of_lucas 10579701800741 3 11 [(2, 2), (5, 1), (3761, 2), (37397, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 3761)
      · exact (by norm_num : Nat.Prime 37397))
    (by decide +kernel) (by decide +kernel)

/-- Across both residual indices, the odd binary half-exponent contains at most one prime factor counted with multiplicity. -/
theorem exclusions {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) :
    (¬ 2657^2 ∣ m) ∧ (¬ 2657*3761 ∣ m) ∧ (¬ 3761^2 ∣ m) := by
  have hb : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary
  refine ⟨?_, ?_, ?_⟩
  · exact excludes_of_seed (d := 2657^2) h only hb om prime28238597
      (by decide) (by decide) (by decide) (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 2 (2*(2657^2)) 28238597 7
        (by decide) (by decide) (by decide +kernel))
  · exact excludes_of_seed (d := 2657*3761) h only hb om prime365782930109
      (by decide) (by decide) (by decide) (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 2 (2*(2657*3761)) 365782930109 7
        (by decide) (by decide) (by decide +kernel))
  · exact excludes_of_seed (d := 3761^2) h only hb om prime10579701800741
      (by decide) (by decide) (by decide) (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 2 (2*(3761^2)) 10579701800741 7
        (by decide) (by decide) (by decide +kernel))

end BinaryResidualMultiplicities
