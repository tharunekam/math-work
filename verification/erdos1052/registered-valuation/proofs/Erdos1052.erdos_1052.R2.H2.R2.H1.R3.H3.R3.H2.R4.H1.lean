import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4

-- Credit: @tharunekam
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

namespace OddComponentBudget

private theorem components {c a : ℕ} (hc : Odd c) (ha : a ≠ 0) :
    (∏ q ∈ (2^a*c).primeFactors, (1 + q ^ (2^a*c).factorization q)) =
    (1 + 2^a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have cn : c ≠ 0 := by obtain ⟨k,h⟩ := hc; omega
  have pn : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have out : 2 ∉ c.primeFactors := fun h => hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have factors : (2^a*c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul pn cn, Nat.primeFactors_prime_pow ha Nat.prime_two]
    simp
  have first : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul pn cn, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat,
      Nat.add_zero]
  rw [factors, Finset.prod_insert out, first]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have diff : q ≠ 2 := fun e => out (e ▸ hq)
  have nonsupp : ¬ q ∣ 2^a := by
    intro h
    have prime := Nat.prime_of_mem_primeFactors hq
    exact diff ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul pn cn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nonsupp,
    Nat.zero_add]

private theorem budget {a c : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : a ≠ 0)
    (hq : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a*c)
    (balance : ((1 + 2^a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2^a*c)) * (∏ q ∈ S, q)) :
    (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
    (∑ q ∈ S, (1 + q).factorization 2) = a+1 := by
  have cn : c ≠ 0 := by obtain ⟨k,h⟩ := hc; omega
  have pn : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have ev : 2 ∣ (2:ℕ)^a := dvd_pow_self 2 ha
  have zfirst : (1 + (2:ℕ)^a).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by intro h; exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_iff_left ev).mpr h))
  have zc := Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat
  have qnon (q) (mem : q ∈ S) : q ≠ 0 := (hq q mem).1.ne_zero
  have oq (q) (mem : q ∈ S) : ¬ 2 ∣ q := by
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hq q mem).1).mp h
    exact (hq _ mem).2 (dvd_mul_of_dvd_left ev c)
  have zS : (∑ q ∈ S, q.factorization 2) = 0 :=
    Finset.sum_eq_zero fun q mem => Nat.factorization_eq_zero_of_not_dvd (oq q mem)
  have L (q : ℕ) (_ : q ∈ c.primeFactors) : (1 + q ^ c.factorization q) ≠ 0 := by omega
  have M (q : ℕ) (_ : q ∈ S) : (1 + q) ≠ 0 := by omega
  have lh := Finset.prod_ne_zero_iff.mpr L
  have mh := Finset.prod_ne_zero_iff.mpr M
  have sh := Finset.prod_ne_zero_iff.mpr qnon
  have fh : (1+(2:ℕ)^a) ≠ 0 := by omega
  have tt := congrArg (fun z : ℕ => z.factorization 2) balance
  rw [Nat.factorization_mul (mul_ne_zero fh lh) mh, Finsupp.add_apply,
    Nat.factorization_mul fh lh, Finsupp.add_apply, zfirst, Nat.zero_add,
    Nat.factorization_prod_apply L, Nat.factorization_prod_apply M,
    Nat.factorization_mul (mul_ne_zero (by decide : (2:ℕ)≠0) (mul_ne_zero pn cn)) sh, Finsupp.add_apply,
    Nat.factorization_mul (by decide : (2:ℕ)≠0) (mul_ne_zero pn cn), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_mul pn cn, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, zc, Nat.factorization_prod_apply qnon, zS] at tt
  omega

/-- An odd component supplies a factor of two, and a component indexed by
a residue-three integer supplies a second factor of two. -/
private theorem weighted_count (S : Finset ℕ) (odd : ∀ q ∈ S, Odd q) :
    S.card + (S.filter (fun q => q % 4 = 3)).card ≤ ∑ q ∈ S, (1+q).factorization 2 := by
  classical
  calc
    S.card + (S.filter (fun q => q % 4 = 3)).card =
        ∑ q ∈ S, (1 + if q % 4 = 3 then 1 else 0 : ℕ) := by
      simp [Finset.sum_add_distrib]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      have nz : 1+q ≠ 0 := by omega
      by_cases residue : q % 4 = 3
      · simp only [if_pos residue]
        apply (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
        change 4 ∣ 1+q
        omega
      · simp only [if_neg residue, add_zero]
        apply (Nat.prime_two.dvd_iff_one_le_factorization nz).mp
        obtain ⟨k,hk⟩ := odd q hq
        omega

end OddComponentBudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4.H1 := by
  intro c a S hc ha
  dsimp only
  intro hs he
  have a0 : a ≠ 0 := by omega
  have split := OddComponentBudget.components hc a0
  rw [split] at he
  have val := OddComponentBudget.budget hc a0 hs he
  have oddS (q : ℕ) (mem : q ∈ S) : Odd q := by
    apply (hs q mem).1.odd_of_ne_two
    intro eq
    subst q
    exact (hs 2 mem).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 a0) c)
  have bound := OddComponentBudget.weighted_count S oddS
  exact ⟨split, val, by omega⟩
