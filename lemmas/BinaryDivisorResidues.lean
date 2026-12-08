import BinarySmallResidues
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3

/-!
Every divisor of the odd binary half-exponent is 1 or 3 modulo 8 when all
repeated odd primes lie in {23, 41, 53, 97}. The public Aurifeuillean prime
witness is due to @PiggeryStudio. The exact order bound is the one in the
canonical reduction of the fixed-large-prime binary exponent problem.
-/

namespace BinaryDivisorResidues

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.EventAurif
  (aurif_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3
  (four_mul_prime_dvd_pred)

/-- Bad prime indices generate an ordinary prime greater than every exception. -/
private theorem no_bad_large_prime {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97)
    (hb : n.factorization 2 = 2 * m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)
    (large : 127 < p) (bad : p % 8 = 5 ∨ p % 8 = 7) : False := by
  obtain ⟨q, hq, q5, q3, seed⟩ := aurif_prime p bad
  have seed4 : q ∣ 4 ^ p + 1 := by
    simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using seed
  have order := four_mul_prime_dvd_pred hp (by omega) hq q5 seed4
  have qpos := hq.two_le
  have lower : 4 * p ≤ q - 1 := Nat.le_of_dvd (by omega) order
  have ordinary : ¬ (q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97) := by omega
  exact BinarySmallResidues.no_seed_two_mod_three h only hb om hd hq (by omega) q5
    ordinary (by omega) seed

theorem prime_residue {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97)
    (hb : n.factorization 2 = 2 * m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨u, huv⟩ := hd
  have oddp : Odd p := (Nat.odd_mul.mp (show Odd (p * u) by rwa [← huv])).1
  have parity := Nat.odd_iff.mp oddp
  by_contra hn
  have bad : p % 8 = 5 ∨ p % 8 = 7 := by omega
  by_cases small : p ≤ 127
  · exact BinarySmallResidues.no_bad_prime_le127 h only hb om hp ⟨u, huv⟩ small bad
  · exact no_bad_large_prime h only hb om hp ⟨u, huv⟩ (by omega) bad

private theorem product_residue (l : List ℕ)
    (good : ∀ p ∈ l, p % 8 = 1 ∨ p % 8 = 3) :
    l.prod % 8 = 1 ∨ l.prod % 8 = 3 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := good a List.mem_cons_self
    have hl := ih (fun p hp => good p (List.mem_cons_of_mem _ hp))
    rw [List.prod_cons, Nat.mul_mod]
    rcases ha with ha | ha <;> rcases hl with hl | hl <;> simp [ha, hl]

/-- The complete divisor restriction, including composite indices and multiplicity. -/
theorem divisor_residue {n m d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97)
    (hb : n.factorization 2 = 2 * m) (om : Odd m) (hd : d ∣ m) :
    d % 8 = 1 ∨ d % 8 = 3 := by
  have mpos : m ≠ 0 := by obtain ⟨u, hu⟩ := om; omega
  have dpos : d ≠ 0 := fun hz => mpos (zero_dvd_iff.mp (hz ▸ hd))
  have good : ∀ p ∈ d.primeFactorsList, p % 8 = 1 ∨ p % 8 = 3 := by
    intro p hp
    exact prime_residue h only hb om (Nat.prime_of_mem_primeFactorsList hp)
      ((Nat.dvd_of_mem_primeFactorsList hp).trans hd)
  simpa only [Nat.prod_primeFactorsList dpos] using product_residue d.primeFactorsList good

end BinaryDivisorResidues
