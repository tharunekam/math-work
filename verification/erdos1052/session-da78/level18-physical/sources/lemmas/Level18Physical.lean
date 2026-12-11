import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
import Level18ProductLaws
import SeedSuccessorSieveRange53e6
import UnitaryOrdinaryPaths
import SeedOrder
import Mathlib.FieldTheory.Finite.Basic

/-! Successor restrictions for an ordinary prime divisor on the repeated-53 branch.
The binary exponent is congruent to two modulo four, as in the level-18 sieve.
The argument for the two reserved primes uses the product argument in the
registered reduction, commit d554da95a30acea5ab7c52a4c101982eb0537797. -/

namespace Level18Physical

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf single_dvd pair_dvd fac_one five_dvd)

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)
    (binary : n.factorization 2 % 4 = 2)

open SeedSuccessorSieve53e6 (IsPrime Laws)

/-- Conversion from the elementary factorization test to Mathlib primality. -/
theorem natPrime {r : ℕ} (hr : IsPrime r) : r.Prime := by
  refine Nat.prime_def_lt.mpr ⟨hr.1, ?_⟩
  intro d lt divides
  obtain ⟨k, hk⟩ := divides
  rcases hr.2 d k hk with one | one
  · exact one
  · rw [one, Nat.mul_one] at hk
    omega

/-- Conversion from Mathlib primality to the factorization criterion. -/
theorem isPrime {r : ℕ} (hr : r.Prime) : IsPrime r :=
  SeedSuccessorSieve53e6.isPrime_of_trialPrime <|
    (SeedSuccessorSieve53e6.trialPrime_iff r).mpr (Nat.prime_def_le_sqrt.mp hr)

include h unique binary in
/-- The components used by the elementary sieve are the actual factors of the
registered unitary-divisor product. -/
noncomputable def components : Level18ProductLaws.Components n where
  component r := 1 + r ^ n.factorization r
  binaryFive := five_dvd binary
  twoDivides := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega)
  single r prime rn := single_dvd h (mem_pf h.2.ne' (natPrime prime) rn)
  pair p q hp pn hq qn distinct :=
    pair_dvd h (mem_pf h.2.ne' (natPrime hp) pn) (mem_pf h.2.ne' (natPrime hq) qn) distinct
  ordinary r prime rn r2 r53 := by
    have v := fac_one h.2.ne' unique (mem_pf h.2.ne' (natPrime prime) rn) r2 r53
    simp only [v, pow_one, Nat.add_comm 1 r]
  simple r prime r2 r53 square :=
    r53 ((unique r).mp ⟨natPrime prime, r2, by simpa only [pow_two] using square⟩)

include h unique binary in
/-- The actual divisors of n satisfy all three recursive sieve laws. -/
theorem laws : Laws (fun r => r ∣ n) :=
  Level18ProductLaws.laws (components h unique binary)

include h unique binary in
/-- Every prime divisor of the cofactor occurs in n, and the entire cofactor
is squarefree. This includes 2 and 53 via the seed row and its exact valuation. -/
theorem cofactor_facts {q c s : ℕ} (prime : q.Prime) (large : 5 < q) (other : q ≠ 53)
    (qn : q ∣ n) (residue : q % 4 = 1) (row : q + 1 = (2*c)*53^s)
    (valuation : (q+1).factorization 53 = s) :
    (¬ 3 ∣ c) ∧ (¬ 5 ∣ c) ∧ (¬ 53 ∣ c) ∧
      (∀ r, IsPrime r → r ∣ c → r ∣ n) ∧
      (∀ r, IsPrime r → ¬ r * r ∣ c) := by
  apply Level18ProductLaws.cofactorFacts (components h unique binary)
    ⟨large, other, isPrime prime⟩ qn residue row
  intro more
  have le := ((by decide : Nat.Prime 53).pow_dvd_iff_le_factorization
    (by omega : q+1 ≠ 0)).mp more
  omega

include h unique binary in
/-- Every genuine cofactor satisfying the seed row conditions passes the
finite successor sieve. -/
theorem cofactor_passes {q c s : ℕ} (prime : q.Prime) (large : 5 < q) (other : q ≠ 53)
    (qn : q ∣ n) (residue : q % 4 = 1) (row : q + 1 = (2*c)*53^s)
    (valuation : (q+1).factorization 53 = s) : SeedSuccessorSieve53e6.passes c = true := by
  obtain ⟨three, five, not53, occurs, squarefree⟩ :=
    cofactor_facts h unique binary prime large other qn residue row valuation
  exact SeedSuccessorSieve53e6.passes_of_factors (laws h unique binary)
    three five not53 occurs squarefree

set_option exponentiation.threshold 1600000

/-- An odd prime divisor of the triple seed factor is 1 modulo 2^19. The
Fermat argument is the one used in PrimeSeedChild.exists_ordinary_successor. -/
theorem seed_residue {q : ℕ} (prime : q.Prime) (large : 2 < q)
    (divisor : q ∣ 53^786432+1) : q % 524288 = 1 := by
  have baseDiv : 53 ∣ (53:ℕ)^786432 := by
    simpa only [Nat.pow_one] using (Nat.pow_dvd_pow 53 (show 1 ≤ 786432 by decide))
  have not53 : ¬ q ∣ 53 := fun d =>
    prime.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_trans d baseDiv)).mp divisor)
  have cop : (53^3 : Nat).Coprime q :=
    (prime.coprime_iff_not_dvd.mpr (fun d => not53 (prime.dvd_of_dvd_pow d))).symm
  have fermat := Nat.ModEq.pow_card_sub_one_eq_one prime cop
  change (53^3)^(q-1) % q = 1 % q at fermat
  rw [Nat.mod_eq_of_lt (show 1 < q by omega)] at fermat
  have cube : (53:ℕ)^786432+1 = (53^(2^18))^3+1 := by
    rw [show (786432:ℕ) = 2^18 * 3 by decide, Nat.pow_mul]
  have seed : q ∣ (53^(2^18))^3+1 := cube ▸ divisor
  exact SeedOrder.cube_seed_residue (k := 18) large seed fermat

private theorem above_two_of_row {q c s : ℕ} (prime : q.Prime)
    (form : q+1 = 2*c*53^s) : 2 < q := by
  have even : 2 ∣ q+1 := ⟨c*53^s, by simpa only [Nat.mul_assoc] using form⟩
  have := prime.two_le
  omega

include h unique binary in
/-- Every genuine triple level-18 seed has residual cofactor greater than 5000. -/
theorem triple_cofactor_gt_5000 {q c s : ℕ} (prime : q.Prime)
    (level : n.factorization 53 % (2*786432) = 786432)
    (divisor : q ∣ 53^786432+1)
    (form : q+1 = 2*c*53^s) (valuation : (q+1).factorization 53 = s) : 5000 < c := by
  have qmin := above_two_of_row prime form
  have res := seed_residue prime qmin divisor
  have large : 5 < q := by omega
  have n53 : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have qn := UnitaryOrdinaryPaths.seed h (by decide : Nat.Prime 53) n53 prime
    (by omega) level divisor
  have pass := cofactor_passes h unique binary prime large (by omega) qn
    (by omega) form valuation
  exact SeedSuccessorSieve53e6.cofactor_gt_5000 (by omega) divisor res form pass

include h unique binary in
/-- The same bound holds at the pure level because its seed factor divides
the triple seed factor. -/
theorem pure_cofactor_gt_5000 {q c s : ℕ} (prime : q.Prime)
    (level : n.factorization 53 % (2*262144) = 262144)
    (divisor : q ∣ 53^262144+1)
    (form : q+1 = 2*c*53^s) (valuation : (q+1).factorization 53 = s) : 5000 < c := by
  have qmin := above_two_of_row prime form
  have odd : Odd (3 : ℕ) := ⟨1, rfl⟩
  have lift : (53:ℕ)^262144+1 ∣ 53^786432+1 := by
    rw [show (786432 : ℕ) = 262144 * 3 by decide, Nat.pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((53 : ℕ)^262144) 1
  have res := seed_residue prime qmin (divisor.trans lift)
  have large : 5 < q := by omega
  have n53 : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have qn := UnitaryOrdinaryPaths.seed h (by decide : Nat.Prime 53) n53 prime
    (by omega) level divisor
  have pass := cofactor_passes h unique binary prime large (by omega) qn
    (by omega) form valuation
  exact SeedSuccessorSieve53e6.cofactor_gt_5000 (by omega) (divisor.trans lift) res form pass

end Level18Physical
