import Level19CofactorA94c
import SemiprimeOutsidePrimes

/-!
# Two new ordinary prime divisors in the level-19 semiprime case

The unitary-product identity supplies the multiplicity and residue constraints.
The only extra factorization assumption is that the specified odd cofactor is
the product of the two ordered primes.
-/

namespace Repeated257.Level19UnitarySemiprime

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

local infixr:80 " ^ₙ " => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))

private theorem balance_of_half (b x e p q : Nat) (hb : b % 2 = 1)
    (h : (b ^ (x ^ e) + 1) / 2 = p * q) : 2 * p * q = b ^ₙ (x ^ₙ e) + 1 := by
  have hodd : b ^ (x ^ e) % 2 = 1 := by rw [Nat.pow_mod, hb, Nat.one_pow]
  have hd : 2 * ((b ^ (x ^ e) + 1) / 2) = b ^ (x ^ e) + 1 := by omega
  rw [h, ← Nat.mul_assoc] at hd
  exact hd

private theorem balance_of_level19 {p q : Nat} (h : Level19Cofactor.oddPart = p * q) :
    2 * p * q = 257 ^ₙ (2 ^ₙ 19) + 1 := by
  unfold Level19Cofactor.oddPart at h
  exact balance_of_half 257 2 19 p q (by decide) h

private theorem root_congruence {r : Nat} (hr : r.Prime) (hd : r ∣ Level19Cofactor.oddPart) :
    r % 1048576 = 1 := by
  obtain ⟨k, hk⟩ := Level19Cofactor.prime_factor_progression hr hd
  rw [show (2 : Nat) ^ 20 = 1048576 by decide] at hk
  omega

private theorem root_avoids {r : Nat} (h : r % 1048576 = 1) :
    r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 257 := ⟨by omega, by omega, by omega⟩

private theorem divisors_of_product (v p q : Nat) (h : v = p * q) : p ∣ v ∧ q ∣ v :=
  ⟨h ▸ Nat.dvd_mul_right p q, h ▸ Nat.dvd_mul_left q p⟩

private theorem component_pair {n a b : Nat} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors) (hab : a ≠ b)
    (ea : n.factorization a = 1) (eb : n.factorization b = 1) :
    (a + 1) * (b + 1) ∣ 2 * n := by
  have sub : ({a, b} : Finset Nat) ⊆ n.primeFactors := by
    intro r hr
    rcases Finset.mem_insert.mp hr with h | h
    · exact h ▸ ha
    · exact Finset.mem_singleton.mp h ▸ hb
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) sub
  rw [Finset.prod_pair hab, prod_eq_two_mul hn, ea, eb, pow_one, pow_one] at hd
  simpa only [Nat.add_comm 1 a, Nat.add_comm 1 b] using hd

private theorem repeated_from_square {n r : Nat}
    (hu : ∀ i : Nat, i.Prime ∧ i ≠ 2 ∧ i ^ 2 ∣ n ↔ i = 257)
    (hr : r.Prime) (hne : r ≠ 2) (hd : r ^ 2 ∣ 2 * n) : r = 257 := by
  have hc : Nat.Coprime r 2 := Nat.coprime_two_right.mpr (hr.odd_of_ne_two hne)
  exact (hu r).mp ⟨hr, hne, (Nat.Coprime.pow_left 2 hc).dvd_of_dvd_mul_left hd⟩

private theorem common_component_prime {n a b r : Nat}
    (hu : ∀ i : Nat, i.Prime ∧ i ≠ 2 ∧ i ^ 2 ∣ n ↔ i = 257)
    (pair : (a + 1) * (b + 1) ∣ 2 * n) (hr : r.Prime) (hne : r ≠ 2)
    (hra : r ∣ a + 1) (hrb : r ∣ b + 1) : r = 257 := by
  apply repeated_from_square hu hr hne
  have hs : r ^ 2 ∣ (a + 1) * (b + 1) := by
    simpa only [pow_two] using Nat.mul_dvd_mul hra hrb
  exact hs.trans pair

private theorem root_mod_three {n r : Nat}
    (hu : ∀ i : Nat, i.Prime ∧ i ≠ 2 ∧ i ^ 2 ∣ n ↔ i = 257)
    (hr : r.Prime) (hcong : r % 1048576 = 1) (pair : (r + 1) * (5 + 1) ∣ 2 * n) :
    r % 3 = 1 := by
  have h0 : ¬ 3 ∣ r := by
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
    omega
  have h2 : ¬ 3 ∣ r + 1 := fun hd =>
    (by decide : (3 : Nat) ≠ 257)
      (common_component_prime (a := r) (b := 5) hu pair Nat.prime_three (by decide) hd (by decide))
  omega

private theorem half_dvd_full {r : Nat} (h : r % 1048576 = 1) : (r + 1) / 2 ∣ r + 1 := by
  have hdec := Nat.mod_add_div r 1048576
  exact Nat.div_dvd_of_dvd (by omega)

private theorem prime_back_to_n {r n : Nat} (hr : r.Prime) (hne : r ≠ 2)
    (hd : r ∣ 2 * n) : r ∣ n :=
  (Nat.coprime_two_right.mpr (hr.odd_of_ne_two hne)).dvd_of_dvd_mul_left hd

/-- Under the unitary-perfect hypotheses, a two-prime factorization of the
level-19 cofactor forces two other distinct prime divisors of the unitary-perfect number. -/
theorem two_new_primes_of_unitary_semiprime {n p q : Nat} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ i : Nat, i.Prime ∧ i ≠ 2 ∧ i ^ 2 ∣ n ↔ i = 257) (h5 : 5 ∣ n)
    (level : n.factorization 257 % (2 * 2 ^ 19) = 2 ^ 19)
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hf : Level19Cofactor.oddPart = p * q) :
    ∃ s t : Nat, s.Prime ∧ t.Prime ∧ s ∣ n ∧ t ∣ n ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ s ∣ (p + 1) / 2 ∧ t ∣ (q + 1) / 2 ∧ s ≠ t ∧
      SemiprimeOutsidePrimes.Outside s p q ∧ SemiprimeOutsidePrimes.Outside t p q := by
  have hQ := (Level19Cofactor.oddPart_constraints hn hu level).1
  obtain ⟨hpQ, hqQ⟩ := divisors_of_product Level19Cofactor.oddPart p q hf
  have hpC := root_congruence hp hpQ
  have hqC := root_congruence hq hqQ
  obtain ⟨hp2, hp5, hp257⟩ := root_avoids hpC
  obtain ⟨hq2, hq5, hq257⟩ := root_avoids hqC
  have mp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpQ.trans hQ, hn.2.ne'⟩
  have mq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqQ.trans hQ, hn.2.ne'⟩
  have m5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5, hn.2.ne'⟩
  have hs := (simple_of_unique_repeated hn.2.ne' hu).2
  have ep := hs p mp hp2 hp257
  have eqn := hs q mq hq2 hq257
  have e5 := hs 5 m5 (by decide) (by decide)
  have hpq := component_pair hn mp mq (Nat.ne_of_lt hlt) ep eqn
  have pairp5 := component_pair hn mp m5 hp5 ep e5
  have pairq5 := component_pair hn mq m5 hq5 eqn e5
  have hp3 := root_mod_three hu hp hpC pairp5
  have hq3 := root_mod_three hu hq hqC pairq5
  have hpc : p + 1 ∣ 2 * n := (Nat.dvd_mul_right (p + 1) (q + 1)).trans hpq
  have hqc : q + 1 ∣ 2 * n := (Nat.dvd_mul_left (q + 1) (p + 1)).trans hpq
  have simple : ¬p ^ 2 ∣ (q + 1) / 2 := by
    intro hd
    exact hp257 (repeated_from_square hu hp hp2 (hd.trans ((half_dvd_full hqC).trans hqc)))
  have shared (r : Nat) (hr : r.Prime) (ho : r % 2 = 1)
      (hrp : r ∣ p + 1) (hrq : r ∣ q + 1) : r = 257 :=
    common_component_prime hu hpq hr (fun he => (by decide : ¬ (2 : Nat) % 2 = 1) (he ▸ ho)) hrp hrq
  obtain ⟨s, t, hsP, htP, hsd, htd, hst, hso, hto⟩ :=
    SemiprimeOutsidePrimes.level19_two_outside_primes hp.one_lt hlt hpC hqC
      (balance_of_level19 hf) hp3 hq3 simple shared
  have hsn := prime_back_to_n hsP hso.1 (hsd.trans ((half_dvd_full hpC).trans hpc))
  have htn := prime_back_to_n htP hto.1 (htd.trans ((half_dvd_full hqC).trans hqc))
  have es := hs s (Nat.mem_primeFactors.mpr ⟨hsP, hsn, hn.2.ne'⟩) hso.1 hso.2.2.2.1
  have et := hs t (Nat.mem_primeFactors.mpr ⟨htP, htn, hn.2.ne'⟩) hto.1 hto.2.2.2.1
  exact ⟨s, t, hsP, htP, hsn, htn, es, et, hsd, htd, hst, hso, hto⟩

end Repeated257.Level19UnitarySemiprime
