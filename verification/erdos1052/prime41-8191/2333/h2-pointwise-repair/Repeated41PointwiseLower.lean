import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Repeated41TenPrimeLower

/-! # A lower bound for the binary exponent in the repeated-41 branch -/

namespace Erdos1052.Repeated41PointwiseLower

set_option maxHeartbeats 1000000 in
/-- In the repeated-41 support branch, the seven forced divisors and the binary
congruence imply the lower bound without assumptions on either exponent's size. -/
theorem lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (ha : padicValNat 2 n % 4 = 2) (h13 : 13 ∣ n) (h127 : 127 ∣ n)
    (h163 : 163 ∣ n) (h1303 : 1303 ∣ n) (h3301 : 3301 ∣ n)
    (h3361 : 3361 ∣ n) (h8191 : 8191 ∣ n) : 3642 ≤ padicValNat 2 n := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  obtain ⟨h41n,hsimp⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by norm_num
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨prime41,h41n,hn.2.ne'⟩) (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨ch,seed,_,_,_,_,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := n.factorization 41) prime41) E
  have mem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
        by simpa only [Finset.mem_singleton] using h41⟩
  have m5 : 5 ∈ P := seed 5 (by norm_num) (by decide) (by decide)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha)
  have m3 : 3 ∈ P := ch 3 (by norm_num) (by decide) (by decide) 5 m5 (by decide)
  have m13 : 13 ∈ P := mem (p := 13) (by norm_num) (by decide) (by decide) h13
  have m7 : 7 ∈ P := ch 7 (by norm_num) (by decide) (by decide) 13 m13 (by decide)
  have m127 : 127 ∈ P := mem (p := 127) (by norm_num) (by decide) (by decide) h127
  have m163 : 163 ∈ P := mem (p := 163) (by norm_num) (by decide) (by decide) h163
  have m1303 : 1303 ∈ P := mem (p := 1303) (by norm_num) (by decide) (by decide) h1303
  have m3301 : 3301 ∈ P := mem (p := 3301) (by norm_num) (by decide) (by decide) h3301
  have m3361 : 3361 ∈ P := mem (p := 3361) (by norm_num) (by decide) (by decide) h3361
  have m8191 : 8191 ∈ P := mem (p := 8191) (by norm_num) (by decide) (by decide) h8191
  have listPrime (p : ℕ) (hp : p ∈ P.toList) : p.Prime :=
    (hP p (Finset.mem_toList.mp hp)).1
  have listOrdinary (p : ℕ) (hp : p ∈ P.toList) : p ≠ 2 ∧ p ≠ 41 := by
    have hpP : p ∈ P := Finset.mem_toList.mp hp
    have h41 : p ∉ ({41} : Finset ℕ) := (Finset.mem_filter.mp hpP).2
    exact ⟨(hP p hpP).2,by simpa only [Finset.mem_singleton] using h41⟩
  have includesCore (p : ℕ) (hp : p ∈ Repeated41ForestSplit.core10) : p ∈ P.toList := by
    apply Finset.mem_toList.mpr
    simp only [Repeated41ForestSplit.core10,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have balance :
      (2^(padicValNat 2 n)+1)*(1+41^(n.factorization 41))*Repeated41ForestSplit.num P.toList =
      2^(padicValNat 2 n+1)*41^(n.factorization 41)*P.toList.prod := by
    rw [Repeated41ForestSplit.num, Finset.prod_map_toList, Finset.prod_toList]
    exact E
  exact Repeated41OrdinaryCover.ten_prime_lower (a := padicValNat 2 n) (e := n.factorization 41)
    P.toList P.nodup_toList listPrime listOrdinary includesCore ha balance

end Erdos1052.Repeated41PointwiseLower
#print axioms Erdos1052.Repeated41PointwiseLower.lower
