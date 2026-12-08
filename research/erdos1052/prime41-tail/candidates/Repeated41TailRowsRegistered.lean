import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1
import Repeated41TailRows

namespace Repeated41TailRowsRegistered
open Repeated41TailRows
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Apply any sound row to the small-prime hypothesis in the registered H2.
The supplier implications are from @adammcarter's reduction; the low-prime
restriction is the one in @jeffreywong7's repeated-41 tail. -/
theorem excludes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (ha : padicValNat 2 n % 4=2)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 18128 → q ≠ 2 → q ≠ 41 →
      q ∈ ([8191,3,5,7,13,127,163,1303,3301,3361] : List ℕ))
    (row : Nat × List Nat) (hr : rowB row = true) : ¬ row.1 ∣ (padicValNat 2 n)/2 := by
  classical
  obtain ⟨h41n, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by norm_num
  obtain ⟨hP,E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨prime41,h41n,hn.2.ne'⟩) (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({41} : Finset ℕ))
  obtain ⟨ch,se,_,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (e:=n.factorization 41) prime41) E
  have valid (p : ℕ) (hp : Admissible p) : p.Prime ∧ p≠2 ∧ p∉({41}:Finset ℕ) := by
    refine ⟨Nat.prime_def.mpr hp.1, ?_, ?_⟩
    · rintro rfl
      exact hp.2 (by decide)
    · intro hm
      have : p=41 := Finset.mem_singleton.mp hm
      subst p
      exact hp.2 (by decide)
  have he : 2*(padicValNat 2 n/2)=padicValNat 2 n := by omega
  apply row_excludes (supported:=fun p => p∈P ∧ p∉anchors) (u:=(padicValNat 2 n)/2)
    (by omega) _ _ _ row hr
  · intro p hp hd
    rw [he] at hd
    obtain ⟨pr,ht,hr⟩ := valid p hp
    exact ⟨se p pr ht hr hd,hp.2⟩
  · rintro p q ⟨hp,_⟩ hq hd
    obtain ⟨pr,ht,hr⟩ := valid q hq
    exact ⟨ch q pr ht hr p hp hd,hq.2⟩
  · rintro p bound ⟨hp,hnc⟩
    obtain ⟨her,h41⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hm⟩ := Finset.mem_erase.mp her
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have small := hsmall p pr hd bound h2 (by simpa only [Finset.mem_singleton] using h41)
    exact hnc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ small))

end Repeated41TailRowsRegistered
