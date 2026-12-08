import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1
import Repeated41TailDivisorClasses

namespace Repeated41TailDivisorClassesRegistered

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The repeated-41 hypotheses imply the two abstract supplier facts used in the
pure arithmetic divisor theorem. -/
theorem restrictions {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=41)
    (ha : padicValNat 2 n%4=2) (ha20 : padicValNat 2 n%20≠10)
    (hd : d ∣ (padicValNat 2 n)/2) : d%8=1 ∨ d%8=3 := by
  classical
  obtain ⟨h41n,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by norm_num
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨prime41,h41n,hn.2.ne'⟩)
    (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_,seed,uniq,_,_,_,_,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=n.factorization 41) prime41) E
  have m5 := seed 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  let u := padicValNat 2 n / 2
  have eu : 2*u=padicValNat 2 n := by dsimp [u]; omega
  apply Repeated41TailDivisorClasses.supplier_classes (u:=u) (by dsimp [u]; omega)
    (by simpa only [eu] using ha20) (fun q => q ∈
      (n.primeFactors.erase 2).filter (fun r => ¬r∈({41}:Finset ℕ))) _ _ hd
  · intro q prime h2 h41 dv
    rw [eu] at dv
    exact seed q (Nat.prime_def_lt'.mpr prime) h2 (by simpa only [Finset.mem_singleton] using h41) dv
  · intro q hq h3
    exact uniq 3 (by norm_num) (by decide) (by decide) q hq 5 m5 h3 (by decide)

end Repeated41TailDivisorClassesRegistered
