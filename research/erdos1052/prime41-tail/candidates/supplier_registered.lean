import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1
import supplier_first

namespace SupplierRegistered

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The Mersenne prime in the canonical tail requires a further ordinary prime
at least 262111. The unitary balance rules out the two exceptional factors. -/
theorem first_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (ha : padicValNat 2 n % 4=2)
    (h3 : ¬3∣padicValNat 2 n) (he : 8∣n.factorization 41) (h8191 : 8191∣n)
    (small : ∀ p : ℕ, p.Prime → p∣n → p≤18128 → p≠2 → p≠41 →
      p ∈ ([8191,3,5,7,13,127,163,1303,3301,3361] : List ℕ)) :
    ∃ p : ℕ, p.Prime ∧ p∣n ∧ 262111≤p ∧ 8191∣p+1 := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  obtain ⟨h41n,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by norm_num
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨prime41,h41n,hn.2.ne'⟩)
    (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_,seed,unique,blocked,_,_,_,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=n.factorization 41) prime41) E
  have qprime : Nat.Prime 8191 := by norm_num
  have mem : 8191∈P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨qprime,h8191,hn.2.ne'⟩⟩,by decide⟩
  have hd : 8191 ∣ (2^(padicValNat 2 n+1)*41^(n.factorization 41))*(∏ p ∈ P,p) :=
    (Finset.dvd_prod_of_mem (fun p : ℕ => p) mem).mul_left _
  rw [←E] at hd
  let t : SupplierObstructions.Sample := ⟨8191,13,1365⟩
  have ht : t ∈ SupplierObstructions.rows := List.Mem.head _
  have no := SupplierObstructions.no_special_supplier t ht ha h3 he
  have supplied : ∃ p ∈ P, 8191 ∣ p+1 := by
    rcases (Nat.Prime.dvd_mul qprime).mp hd with special|ordinary
    · rcases (Nat.Prime.dvd_mul qprime).mp special with bin|rep
      · exact (no.1 bin).elim
      · exact (no.2 (by simpa only [Nat.add_comm 1] using rep)).elim
    · exact (Prime.dvd_finsetProd_iff qprime.prime _).mp ordinary
  obtain ⟨p,hp,hq⟩ := supplied
  obtain ⟨inE,p41⟩ := Finset.mem_filter.mp hp
  obtain ⟨p2,inN⟩ := Finset.mem_erase.mp inE
  have pprime := (Nat.mem_primeFactors.mp inN).1
  have pd := (Nat.mem_primeFactors.mp inN).2.1
  have np41 : p≠41 := by simpa only [Finset.mem_singleton] using p41
  have big : 18128<p := by
    by_contra h
    have m := small p pprime pd (by omega) p2 np41
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hq
  have hf := five_dvd_two_pow_add_one ha
  have m5 : 5∈P := seed 5 (by norm_num) (by decide) (by decide) hf
  have no5 : ¬5∣p+1 := blocked 5 (by norm_num) (by decide) (by decide) hf p hp
  have no3 : ¬3∣p+1 := by
    intro d
    have eq := unique 3 (by norm_num) (by decide) (by decide) p hp 5 m5 d (by decide)
    omega
  have lo := SupplierFirst.lower_bound big ⟨pprime.one_lt,by
    intro d dpos dlt zero
    rcases (Nat.dvd_prime pprime).mp (Nat.dvd_of_mod_eq_zero zero) with e|e <;> omega⟩ hq no3 no5
  exact ⟨p,pprime,pd,lo,hq⟩

end SupplierRegistered
