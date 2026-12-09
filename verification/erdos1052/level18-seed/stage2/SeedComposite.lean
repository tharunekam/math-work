import UnitaryOrdinaryPaths
import SeedCofactorRoots

/-! Conditional compositeness of two level-18 cofactors of the 53 component. -/
namespace SeedComposite

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf odd_dvd single_dvd)
open SeedResidues (pure triple)

private def vertices : List ℕ := [3, 5, 17, 19, 23, 67, 1747]

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

include unique

private theorem ordinary : ∀ p ∈ vertices, p.Prime ∧ p ≠ 2 ∧ ¬ p^2 ∣ n := by
  intro p hp
  have cert : p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
    simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by decide, by decide⟩
  exact ⟨cert.1, cert.2.1, fun sq => cert.2.2 ((unique p).mp ⟨cert.1, cert.2.1, sq⟩)⟩

include h

/-- The ordinary divisor 67 would force 17 and then a repeated factor 3. -/
theorem not_dvd_67 : ¬ 67 ∣ n := by
  intro dn
  exact UnitaryOrdinaryPaths.square h (ordinary unique) (q := 67) (p := 17) (r := 3)
    [17] (by decide) (by decide) dn (by decide) (by decide)

/-- The 19 and 23 branches from 1747 reach distinct suppliers 5 and 23 of 3. -/
theorem not_dvd_1747 : ¬ 1747 ∣ n := by
  intro dn
  exact UnitaryOrdinaryPaths.collision h (ordinary unique) (q := 1747) (p := 5) (s := 23) (r := 3)
    [19, 5] [23] (by decide) (by decide) dn (by decide) (by decide)
    (by decide) (by decide) (by decide)

private theorem cofactor_not_prime {q r m : ℕ}
    (level : n.factorization 53 % (2*m) = m) (root : q ∣ 53^m + 1)
    (rp : r.Prime) (r2 : r ≠ 2) (r3 : ¬ r ∣ 2 + 1) (r54 : ¬ r ∣ 53 + 1)
    (successor : r ∣ q + 1) (excluded : ¬ r ∣ n) : ¬ q.Prime := by
  intro qp
  have q2 : q ≠ 2 := fun e => r3 (e ▸ successor)
  have q53 : q ≠ 53 := fun e => r54 (e ▸ successor)
  have n53 : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have qn := UnitaryOrdinaryPaths.seed h (by norm_num : Nat.Prime 53) n53 qp q2 level root
  have pos := (qp.dvd_iff_one_le_factorization h.2.ne').mp qn
  have small : ¬ 2 ≤ n.factorization q := fun le =>
    q53 ((unique q).mp ⟨qp, q2, (qp.pow_dvd_iff_le_factorization h.2.ne').mpr le⟩)
  have exp : n.factorization q = 1 := by omega
  have form := single_dvd h (mem_pf h.2.ne' qp qn)
  rw [exp, pow_one, Nat.add_comm 1] at form
  exact excluded (odd_dvd ((Nat.coprime_primes rp Nat.prime_two).mpr r2) (successor.trans form))

set_option exponentiation.threshold 800000

/-- At level 2^18, the whole odd cofactor cannot itself be the prime seed. -/
theorem pure_not_prime (level : n.factorization 53 % (2*262144) = 262144) :
    ¬ Nat.Prime pure := by
  exact cofactor_not_prime h unique level SeedCofactorRoots.pure_dvd (by norm_num : Nat.Prime 67)
    (by decide) (by decide) (by decide) SeedResidues.pure_next (not_dvd_67 h unique)

/-- At level 3·2^18, the whole cyclotomic cofactor cannot itself be the prime seed. -/
theorem triple_not_prime (level : n.factorization 53 % (2*786432) = 786432) :
    ¬ Nat.Prime triple := by
  exact cofactor_not_prime h unique level SeedCofactorRoots.triple_dvd (by norm_num : Nat.Prime 1747)
    (by decide) (by decide) (by decide) SeedResidues.triple_next (not_dvd_1747 h unique)

end SeedComposite
