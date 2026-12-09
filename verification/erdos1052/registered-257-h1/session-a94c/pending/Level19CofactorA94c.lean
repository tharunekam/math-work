import CofactorArithmetic
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# The odd cofactor at level 19 of the repeated prime 257

The level condition forces the odd part of Fermat's expression to divide the
unitary perfect number. Its residue modulo 98 excludes a prime cofactor.
-/

namespace Level19Cofactor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def oddPart : ℕ := (257 ^ (2 ^ 19 : ℕ) + 1) / 2

-- Use the natural-power instance of the Init residue certificate in its hypothesis.
local infixr:80 " ^ₙ " => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))

private theorem odd_part_arithmetic_at (x e : ℕ) (he : x ^ e ≠ 0)
    (hr : 257 ^ₙ (x ^ₙ e) % 196 = 193) :
    let b := 257 ^ (x ^ e)
    let q := (b + 1) / 2
    q.Coprime 2 ∧ 1 < q ∧ ¬257 ∣ q ∧ 49 ∣ 1 + q ∧ 2 * q = b + 1 := by
  have h := @Level19Numerics.half_data (257 ^ (x ^ e)) hr (dvd_pow_self 257 he)
  exact ⟨Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h.1), h.2⟩

private theorem odd_part_arithmetic :
    oddPart.Coprime 2 ∧ 1 < oddPart ∧ ¬ 257 ∣ oddPart ∧
      49 ∣ 1 + oddPart ∧ 2 * oddPart = 257 ^ (2 ^ 19 : ℕ) + 1 := by
  unfold oddPart
  exact odd_part_arithmetic_at 2 19 (by decide) Level19Numerics.residue

private theorem component_dvd {e k : ℕ} (hk : e % (2 * k) = k) :
    257 ^ k + 1 ∣ 257 ^ e + 1 := by
  have he : e = k * (2 * (e / (2 * k)) + 1) := by
    calc
      e = k + 2 * k * (e / (2 * k)) := by
        simpa [hk] using (Nat.mod_add_div e (2*k)).symm
      _ = _ := by ring
  conv_rhs => rw [he, pow_mul]
  have ho : Odd (2 * (e / (2 * k)) + 1) := ⟨_, rfl⟩
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (257 ^ k) 1

theorem oddPart_constraints {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (level : n.factorization 257 % (2 * 2 ^ 19) = 2 ^ 19) :
    oddPart ∣ n ∧ Squarefree oddPart ∧ ¬ oddPart.Prime := by
  obtain ⟨hodd, _, h257, h49, hdouble⟩ := odd_part_arithmetic
  have factor {p : ℕ} (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have he : n.factorization 257 ≠ 0 := by
    intro h
    simp [h] at level
  have hp257 : 257 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact he
  have hdiv : oddPart ∣ n := by
    apply hodd.dvd_of_dvd_mul_left
    have hd : oddPart ∣ 257 ^ (2 ^ 19 : ℕ) + 1 :=
      ⟨2, hdouble.symm.trans (Nat.mul_comm 2 oddPart)⟩
    exact hd.trans ((component_dvd level).trans (by simpa only [add_comm] using factor hp257))
  refine ⟨hdiv, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    have hpq : p ∣ oddPart := (dvd_mul_right p p).trans hd
    have hne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hpq dvd_rfl) hodd
    exact h257 (((hu p).mp ⟨hp, hne, by simpa only [pow_two] using hd.trans hdiv⟩) ▸ hpq)
  · intro hprime
    have hneq : oddPart ≠ 257 := by
      intro h
      apply h257
      rw [h]
    have hne2 : oddPart ≠ 2 := by
      intro h
      rw [h] at hodd
      exact (by decide : ¬ Nat.Coprime 2 2) hodd
    have hm := Nat.mem_primeFactors.mpr ⟨hprime, hdiv, hn.2.ne'⟩
    have hs := (simple_of_unique_repeated hn.2.ne' hu).2 oddPart hm hne2 hneq
    have hd := factor hm
    rw [hs, pow_one] at hd
    have h7 : 7 ^ 2 ∣ n :=
      (by decide : (7 ^ 2).Coprime 2).dvd_of_dvd_mul_left (h49.trans hd)
    exact (by decide : (7 : ℕ) ≠ 257) ((hu 7).mp ⟨by decide, by decide, h7⟩)

theorem prime_factor_progression {p : ℕ} (hp : p.Prime) (hd : p ∣ oddPart) :
    ∃ k : ℕ, p = k * 2 ^ 20 + 1 := by
  obtain ⟨hodd, _, _, _, hdouble⟩ := odd_part_arithmetic
  have hne : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hd dvd_rfl) hodd
  apply Nat.pow_pow_add_primeFactors_one_lt (a := 257) (n := 19) hp hne
  rw [← hdouble]
  exact hd.trans (dvd_mul_left oddPart 2)

theorem two_distinct_prime_factors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (level : n.factorization 257 % (2 * 2 ^ 19) = 2 ^ 19) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ oddPart ∧ q ∣ oddPart := by
  obtain ⟨_, hs, hc⟩ := oddPart_constraints hn hu level
  have hpow : ¬ IsPrimePow oddPart :=
    fun h => hc (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, h⟩)
  obtain ⟨p, hp, q, hq, hne⟩ :=
    (Nat.not_isPrimePow_iff_nontrivial_of_two_le odd_part_arithmetic.2.1).mp hpow
  exact ⟨p, q, Nat.prime_of_mem_primeFactors hp, Nat.prime_of_mem_primeFactors hq, hne,
    Nat.dvd_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hq⟩

end Level19Cofactor
