import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
import Repeated53Levels

namespace BinaryResidualTripleExclusions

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

private theorem child {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n S)
    (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (pr : r.Prime) (r2 : r ≠ 2) (divisor : r ∣ q+1) : r ∈ n.primeFactors :=
  mem_pf h.2.ne' pr (odd_dvd ((Nat.coprime_primes pr Nat.prime_two).mpr r2)
    ((edge h only qm q2 qz divisor).trans (single_dvd h qm)))

private theorem collide {n q s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (sm : s ∈ n.primeFactors) (qs : q ≠ s) (pr : r.Prime)
    (r2 : r ≠ 2) (left : r ∣ C n q) (right : r ∣ C n s) : r^2 ∣ n := by
  apply odd_dvd (((Nat.coprime_primes pr Nat.prime_two).mpr r2).pow_left 2)
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm sm qs)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private theorem prime11374631 : Nat.Prime 11374631 :=
  Repeated53Levels.prime_of_lucas 11374631 7 6 [(2,1), (5,1), (41,1), (27743,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 27743))
    (by decide +kernel) (by decide +kernel)

private theorem prime159421 : Nat.Prime 159421 :=
  Repeated53Levels.prime_of_lucas 159421 6 5 [(2,2), (3,1), (5,1), (2657,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 2657))
    (by decide +kernel) (by decide +kernel)

private theorem prime235734677622601 : Nat.Prime 235734677622601 :=
  Repeated53Levels.prime_of_lucas 235734677622601 7 12 [(2,3), (3,1), (5,2), (13,1), (2657,1), (11374631,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 2657)
      · exact prime11374631)
    (by decide +kernel) (by decide +kernel)

private theorem prime781505713 : Nat.Prime 781505713 :=
  Repeated53Levels.prime_of_lucas 781505713 5 8 [(2,4), (3,3), (13,1), (37,1), (3761,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 3761))
    (by decide +kernel) (by decide +kernel)

private theorem prime45605887 : Nat.Prime 45605887 :=
  Repeated53Levels.prime_of_lucas 45605887 3 7 [(2,1), (3,1), (43,1), (47,1), (3761,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 3761))
    (by decide +kernel) (by decide +kernel)

private theorem prime91211773 : Nat.Prime 91211773 :=
  Repeated53Levels.prime_of_lucas 91211773 5 7 [(2,2), (3,1), (43,1), (47,1), (3761,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 3761))
    (by decide +kernel) (by decide +kernel)

/-- The first binary seed at index 7971 excludes that index whenever its
ordinary chain and its repeated recipient avoid the allowed support. -/
theorem excludes_7971_of_support {n m : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q)
    (hb : n.factorization 2 = 2*m) (om : Odd m)
    (ordinary : ¬ S 159421 ∧ ¬ S 79 ∧ ¬ S 1009 ∧ ¬ S 5) : ¬7971 ∣ m := by
  rintro hd
  obtain ⟨h159421, h79, h1009, h5⟩ := ordinary
  have m159421 : 159421 ∈ n.primeFactors := source h hb om hd prime159421 (by decide) (by decide +kernel)
  have m79 : 79 ∈ n.primeFactors := child h only m159421 (by decide) h159421 (by norm_num : Nat.Prime 79) (by decide) (by decide)
  have m1009 : 1009 ∈ n.primeFactors := child h only m159421 (by decide) h159421 (by norm_num : Nat.Prime 1009) (by decide) (by decide)
  have sqr : 5^2 ∣ n := collide h m79 m1009 (by decide) (by norm_num : Nat.Prime 5) (by decide)
    (edge h only m79 (by decide) h79 (by decide))
    (edge h only m1009 (by decide) h1009 (by decide))
  exact h5 (only 5 (by norm_num : Nat.Prime 5) (by decide) sqr)

/-- The first binary seed at index 11283 excludes that index whenever its
ordinary chain and its repeated recipient avoid the allowed support. -/
theorem excludes_11283_of_support {n m : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q)
    (hb : n.factorization 2 = 2*m) (om : Odd m)
    (ordinary : ¬ S 781505713 ∧ ¬ S 12539 ∧ ¬ S 11) : ¬11283 ∣ m := by
  rintro hd
  obtain ⟨h781505713, h12539, h11⟩ := ordinary
  have m781505713 : 781505713 ∈ n.primeFactors := source h hb om hd prime781505713 (by decide) (by decide +kernel)
  have m12539 : 12539 ∈ n.primeFactors := child h only m781505713 (by decide) h781505713 (by norm_num : Nat.Prime 12539) (by decide) (by decide)
  have sqr : 11^2 ∣ n := collide h m781505713 m12539 (by decide) (by norm_num : Nat.Prime 11) (by decide)
    (edge h only m781505713 (by decide) h781505713 (by decide))
    (edge h only m12539 (by decide) h12539 (by decide))
  exact h11 (only 11 (by norm_num : Nat.Prime 11) (by decide) sqr)

/-- Both triple residuals are excluded for every possible repeated odd prime. -/
theorem exclusions {n m z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q = z)
    (hb : n.factorization 2 = 2*m) (om : Odd m) : (¬7971 ∣ m) ∧ (¬11283 ∣ m) := by
  constructor
  · intro hd
    by_cases good : 159421 ≠ z ∧ 79 ≠ z ∧ 1009 ≠ z ∧ 5 ≠ z
    · exact excludes_7971_of_support (S := fun q => q = z) h only hb om good hd
    ·
      have m235734677622601 : 235734677622601 ∈ n.primeFactors := source h hb om hd prime235734677622601 (by decide) (by decide +kernel)
      have m17 : 17 ∈ n.primeFactors := child h only m235734677622601 (by decide) (by omega) (by norm_num : Nat.Prime 17) (by decide) (by decide)
      have sqr : 3^2 ∣ n := odd_dvd (by decide : Nat.Coprime (3^2) 2)
        ((edge h only m17 (by decide) (by omega) (by decide : 3^2 ∣ 17+1)).trans (single_dvd h m17))
      have := only 3 Nat.prime_three (by decide) sqr
      omega
  · intro hd
    by_cases good : 781505713 ≠ z ∧ 12539 ≠ z ∧ 11 ≠ z
    · exact excludes_11283_of_support (S := fun q => q = z) h only hb om good hd
    ·
      have m91211773 : 91211773 ∈ n.primeFactors := source h hb om hd prime91211773 (by decide) (by decide +kernel)
      have m45605887 : 45605887 ∈ n.primeFactors := child h only m91211773 (by decide) (by omega) prime45605887 (by decide) (by decide)
      have m44537 : 44537 ∈ n.primeFactors := child h only m45605887 (by decide) (by omega) (by norm_num : Nat.Prime 44537) (by decide) (by decide)
      have m571 : 571 ∈ n.primeFactors := child h only m44537 (by decide) (by omega) (by norm_num : Nat.Prime 571) (by decide) (by decide)
      have sqr : 13^2 ∣ n := collide h m44537 m571 (by decide) (by norm_num : Nat.Prime 13) (by decide)
        (edge h only m44537 (by decide) (by omega) (by decide))
        (edge h only m571 (by decide) (by omega) (by decide))
      have := only 13 (by norm_num : Nat.Prime 13) (by decide) sqr
      omega

end BinaryResidualTripleExclusions
