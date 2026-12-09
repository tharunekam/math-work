import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H1_R1
import UnitaryAt
import FactorCases

/-!
# Level-19 cofactor cases in the repeated-257 branch

The parent reduction and its inherited congruence exclusions are due to @jannces.
The semiprime case records the two simple primes forced by the two half-successors.
The other case records three ordered simple prime divisors of the cofactor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H1_R1_H1_R1

/-- Bound the binary exponent when the level-19 cofactor is semiprime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → 5 ∣ n →
    let e := n.factorization 257
    e % (2 * 2^19) = 2^19 →
    (∀ t ∈ ({13, 19, 41, 47, 59, 67, 73, 83, 109, 113, 131, 163, 193, 227, 241, 251, 263, 281, 367, 461, 467, 491, 509, 563, 571, 577, 587, 599} : Finset ℕ), ¬ t ∣ e) →
    (∀ s ∈ ({7, 29, 37, 47, 53, 67, 89, 113, 131, 163, 179, 191, 211, 223, 227, 233, 239, 263, 277, 307, 317, 331, 359, 373, 383, 389} : Finset ℕ), ¬ s ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    let Q : ℕ := (257 ^ (2 ^ 19 : ℕ) + 1) / 2
    (∃ p q s t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ Q = p * q ∧
      s.Prime ∧ t.Prime ∧ s ∣ n ∧ t ∣ n ∧ n.factorization s = 1 ∧ n.factorization t = 1 ∧
      s ∣ (p + 1) / 2 ∧ t ∣ (q + 1) / 2 ∧ s ≠ t ∧
      (s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 5 ∧ s ≠ 257 ∧ s ≠ p ∧ s ≠ q) ∧
      (t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 5 ∧ t ≠ 257 ∧ t ≠ p ∧ t ≠ q)) → padicValNat 2 n ≤ A

/-- Bound the binary exponent when the level-19 cofactor has at least three prime divisors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → 5 ∣ n →
    let e := n.factorization 257
    e % (2 * 2^19) = 2^19 →
    (∀ t ∈ ({13, 19, 41, 47, 59, 67, 73, 83, 109, 113, 131, 163, 193, 227, 241, 251, 263, 281, 367, 461, 467, 491, 509, 563, 571, 577, 587, 599} : Finset ℕ), ¬ t ∣ e) →
    (∀ s ∈ ({7, 29, 37, 47, 53, 67, 89, 113, 131, 163, 179, 191, 211, 223, 227, 233, 239, 263, 277, 307, 317, 331, 359, 373, 383, 389} : Finset ℕ), ¬ s ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    let Q : ℕ := (257 ^ (2 ^ 19 : ℕ) + 1) / 2
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      p ∣ Q ∧ q ∣ Q ∧ r ∣ Q ∧ p % 1048576 = 1 ∧ q % 1048576 = 1 ∧ r % 1048576 = 1 ∧
      n.factorization p = 1 ∧ n.factorization q = 1 ∧ n.factorization r = 1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu h8 heven h5 e level hexclusions hbinary hthree
  let Q : ℕ := (257 ^ (2 ^ 19 : ℕ) + 1) / 2
  have hQ : Q = (257 ^ (2 ^ 19 : ℕ) + 1) / 2 := rfl
  obtain ⟨hQn, hsq, _⟩ := Level19Cofactor.oddPart_constraints (Q := Q) hQ hn hu level
  have htwo := Level19Cofactor.two_distinct_prime_factors (Q := Q) hQ hn hu level
  rcases Level19Cofactor.factor_cases_of_squarefree hsq htwo with
    ⟨p, q, hp, hq, hpq, hf⟩ | ⟨p, q, r, hp, hq, hr, hpq, hqr, hpQ, hqQ, hrQ⟩
  · obtain ⟨s, t, hs, ht, hsn, htn, es, et, hsd, htd, hst, hso, hto⟩ :=
      Repeated257.Level19UnitarySemiprime.two_new_primes_of_unitary_semiprime
        (Q := Q) hQ hn hu h5 level hp hq hpq hf
    apply le_max_of_le_left
    apply hA n hn hu h8 heven h5 level hexclusions hbinary hthree
    exact ⟨p, q, s, t, hp, hq, hpq, hf, hs, ht, hsn, htn, es, et, hsd, htd, hst, hso, hto⟩
  · have roots (v : ℕ) (hv : v.Prime) (hd : v ∣ Q) :
        v % 1048576 = 1 ∧ n.factorization v = 1 := by
      obtain ⟨k, hk⟩ := Level19Cofactor.prime_factor_progression (Q := Q) hQ hv hd
      rw [show (2 : ℕ) ^ 20 = 1048576 by decide] at hk
      have hres : v % 1048576 = 1 := by
        rw [hk, Nat.add_comm (k * 1048576) 1, Nat.mul_comm k 1048576, Nat.add_mul_mod_self_left]
      have hv2 : v ≠ 2 := fun h => (by decide : ¬ (2 : ℕ) % 1048576 = 1) (h ▸ hres)
      have hv257 : v ≠ 257 := fun h => (by decide : ¬ (257 : ℕ) % 1048576 = 1) (h ▸ hres)
      have hm : v ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hv, hd.trans hQn, hn.2.ne'⟩
      have hsimple := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated
        hn.2.ne' hu).2 v hm hv2 hv257
      exact ⟨hres, hsimple⟩
    obtain ⟨hpmod, ep⟩ := roots p hp hpQ
    obtain ⟨hqmod, eqn⟩ := roots q hq hqQ
    obtain ⟨hrmod, er⟩ := roots r hr hrQ
    apply le_max_of_le_right
    apply hB n hn hu h8 heven h5 level hexclusions hbinary hthree
    exact ⟨p, q, r, hp, hq, hr, hpq, hqr, hpQ, hqQ, hrQ, hpmod, hqmod, hrmod, ep, eqn, er⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H1_R1_H1_R1
