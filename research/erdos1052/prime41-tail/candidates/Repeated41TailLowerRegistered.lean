import Repeated41TailRowsRegistered
import Repeated41TailDivisorClasses
import Repeated41TailLower

namespace Repeated41TailLowerRegistered
open Repeated41TailRowsSmall (rows00 rows00_pass)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Under the registered repeated-41 hypotheses, the exponent is at least 262
and every nontrivial divisor of its odd half is at least 131. -/
theorem lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (ha : padicValNat 2 n % 4=2)
    (h20 : padicValNat 2 n%20≠10) (h28 : padicValNat 2 n%28≠14)
    (h64 : 64≤padicValNat 2 n) (h3 : ¬3∣padicValNat 2 n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 18128 → q ≠ 2 → q ≠ 41 →
      q ∈ ([8191,3,5,7,13,127,163,1303,3301,3361] : List ℕ)) :
    (∀ d, d ∣ (padicValNat 2 n)/2 → 2≤d → 131≤d) ∧ 262≤padicValNat 2 n := by
  classical
  obtain ⟨h41n,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by norm_num
  obtain ⟨hP,E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨prime41,h41n,hn.2.ne'⟩) (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({41} : Finset ℕ))
  obtain ⟨_,se,uniq,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (e:=n.factorization 41) prime41) E
  have five : 5∈P := se 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  have he : 2*((padicValNat 2 n)/2)=padicValNat 2 n := by omega
  apply Repeated41TailLower.exponent_lower ha h20 h28 h64 h3
  · intro d hd
    apply Repeated41TailDivisorClasses.supplier_classes (u:=(padicValNat 2 n)/2)
      (by omega) (by simpa only [he] using h20) (fun q => q∈P) _ _ hd
    · intro q hq h2 h41 hv
      rw [he] at hv
      exact se q (Nat.prime_def_lt'.mpr hq) h2 (by simpa only [Finset.mem_singleton] using h41) hv
    · intro q hq hd3
      exact uniq 3 (by norm_num) (by decide) (by decide) q hq 5 five hd3 (by decide)
  · intro r hr
    exact Repeated41TailRowsRegistered.excludes hn hs ha hsmall r
      (List.all_eq_true.mp rows00_pass r hr)

end Repeated41TailLowerRegistered
