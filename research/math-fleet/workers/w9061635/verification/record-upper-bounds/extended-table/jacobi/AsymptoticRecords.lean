import OMAReductions.R_oeis_a059958_R1_H2_R1
import CoveredPredecessor
import BoundedMultiplier
import PrimeMassCharacter

namespace WilsonOneSided
open Finset OMA.S_oeis_a059958

private theorem no_prime_factor_outside (p : ℕ) (hp : p.Prime) (T : Finset ℕ)
    (pr : ∀ t ∈ T,t.Prime) (out : p ∉ T) : ¬p ∣ ∏ t ∈ T,t := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using hp.not_dvd_one
  | @insert t T ht ih =>
    rw [Finset.prod_insert ht]
    intro divides
    rcases hp.dvd_mul.mp divides with d | d
    · have e := (Nat.prime_dvd_prime_iff_eq hp (pr t (mem_insert_self _ _))).mp d
      apply out
      simp [e]
    · exact ih (fun r hr => pr r (mem_insert_of_mem hr)) (fun h => out (mem_insert_of_mem h)) d

/-- Given an arbitrary factor K, beyond a fixed level the first Wilson
record is at most the first-(n−1)-prime product divided by 2K. -/
theorem arbitrary_record_prefix_bound (K : ℕ) (hK : 2 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, 2*K*(a n+1) ≤ ∏ p ∈ (range (n-1)).image (Nat.nth Nat.Prime),p := by
  classical
  let L := (K+1)^2*(K+2)
  obtain ⟨B,good,mass⟩ := finite_prime_mass (2*L+1) K
  have heavy : ((K:ℝ)+1)^2*((K:ℝ)+2) < ∑ p ∈ B,1/(p:ℝ) := by
    have val : (L:ℝ)=((K:ℝ)+1)^2*((K:ℝ)+2) := by simp [L]
    push_cast at mass
    linarith
  have bpr (p : ℕ) (hp : p ∈ B) := (good p hp).1
  have oddB : 2 ∉ B := by
    intro h
    have := (good 2 h).2
    omega
  obtain ⟨Q,Qpr,Q2,QB,minus,one⟩ := prime_character B bpr oddB
  let E := insert 2 B
  let F := insert Q E
  let N := F.sup (Nat.count Nat.Prime) + B.card + 5
  refine ⟨N,?_⟩
  intro n hn
  let A := (range (n-1)).image (Nat.nth Nat.Prime)
  let T := A \ E
  let D := ∏ p ∈ T,p
  let M := ∏ p ∈ B,p
  have nbig : B.card+5 ≤ n := by dsimp [N] at hn; omega
  have primeA (p : ℕ) (hp : p ∈ A) : p.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have sub : F ⊆ A := by
    intro p hp
    have count := Finset.le_sup (s:=F) (f:=Nat.count Nat.Prime) hp
    have pr : p.Prime := by
      rcases mem_insert.mp hp with rfl | hp
      · exact Qpr
      rcases mem_insert.mp hp with rfl | hp
      · exact Nat.prime_two
      · exact bpr p hp
    apply mem_image.mpr
    refine ⟨Nat.count Nat.Prime p,mem_range.mpr ?_,Nat.nth_count pr⟩
    dsimp [N] at hn
    omega
  have inA : E ⊆ A := fun p hp => sub (mem_insert_of_mem hp)
  have qt : Q ∈ T := mem_sdiff.mpr ⟨sub (mem_insert_self _ _),by simpa [E,Q2] using QB⟩
  have primeT (p : ℕ) (hp : p ∈ T) := primeA p (mem_sdiff.mp hp).1
  have oddT : 2 ∉ T := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have dis : Disjoint T B := by
    apply Finset.disjoint_left.mpr
    intro p ht hb
    exact (mem_sdiff.mp ht).2 (mem_insert_of_mem hb)
  have units (p : ℕ) (hp : p ∈ B) : ¬p ∣ D :=
    no_prime_factor_outside p (bpr p hp) T primeT (fun ht => Finset.disjoint_left.mp dis ht hp)
  have Dpos : 0 < D := Finset.prod_pos (fun p hp => (primeT p hp).pos)
  have Qdiv : Q ∣ D := Finset.dvd_prod_of_mem id qt
  have Dlarge : 2 ≤ D := Qpr.two_le.trans (Nat.le_of_dvd Dpos Qdiv)
  obtain ⟨j,jpos,bound,cover⟩ := bounded_multiplier hK Dpos B bpr (fun p hp => (good p hp).2)
    units heavy
  obtain ⟨S,card,prime,dvd⟩ := WilsonJacobi.covered_predecessor T B Dlarge jpos rfl
    primeT bpr dis oddT oddB Qdiv minus one cover
  have cardA : A.card=n-1 := by
    change ((range (n-1)).image (Nat.nth Nat.Prime)).card=n-1
    rw [card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),card_range]
  have cardT : T.card=n-1-(B.card+1) := by
    change (A\E).card=_
    rw [card_sdiff_of_subset inA,cardA,show E.card=B.card+1 from card_insert_of_notMem oddB]
  have level : S.card=n := by omega
  have big : 2 ≤ j*D := Dlarge.trans (Nat.le_mul_of_pos_left _ jpos)
  have pred : j*D-1+1=j*D := by omega
  have original : (∏ p ∈ S,p) ∣ (j*D-1)*(j*D-1+1) := by rw [pred]; exact dvd
  have amin := Record23.least_le (by omega : 0 < j*D-1)
    (Record23.count_ge_of_prod_dvd (by omega : 0 < j*D-1) S prime level original)
  have le : a n+1 ≤ j*D := by omega
  have reconstruct : D*(∏ p ∈ E,p)=∏ p ∈ A,p := Finset.prod_sdiff (f:=id) inA
  have evalE : (∏ p ∈ E,p)=2*M := Finset.prod_insert oddB
  calc
    2*K*(a n+1) ≤ 2*K*(j*D) := Nat.mul_le_mul_left _ le
    _ = 2*(K*j)*D := by ring
    _ ≤ 2*M*D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 bound)
    _ = ∏ p ∈ A,p := by rw [←reconstruct,evalE]; ring

open Filter Topology in
/-- The Wilson first-record sequence divided by the product of the first
n−1 primes tends to zero. This is the little-o form of the uniform bounds. -/
theorem tendsto_record_div_prime_prefix :
    Tendsto (fun n : ℕ => (a n:ℝ)/((∏ p ∈ (range (n-1)).image (Nat.nth Nat.Prime),p : ℕ):ℝ))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro eps epos
  obtain ⟨t,ht⟩ : ∃ t : ℕ, 1/eps < (t:ℝ) := exists_nat_gt _
  let K := t+2
  have k2 : 2 ≤ K := by dsimp [K]; omega
  have KR : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have ek : 1 < eps*(K:ℝ) := by
    have q := (div_lt_iff₀ epos).mp ht
    have larger : (t:ℝ) ≤ K := by exact_mod_cast (show t ≤ K by dsimp [K]; omega)
    nlinarith [mul_le_mul_of_nonneg_left larger epos.le]
  obtain ⟨N,uniform⟩ := arbitrary_record_prefix_bound K k2
  refine ⟨N,?_⟩
  intro n hn
  let A := (range (n-1)).image (Nat.nth Nat.Prime)
  let P := ∏ p ∈ A,p
  have posP : 0 < P := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos
  have RP : 0 < (P:ℝ) := by exact_mod_cast posP
  have natCap : 2*K*(a n+1) ≤ P := uniform n hn
  have cap : 2*(K:ℝ)*((a n:ℝ)+1) ≤ (P:ℝ) := by exact_mod_cast natCap
  have lower : 0 ≤ (a n:ℝ) := Nat.cast_nonneg _
  have weak : (a n:ℝ)*(K:ℝ) ≤ (P:ℝ) := by nlinarith [mul_nonneg lower KR.le]
  have small : (a n:ℝ)/(P:ℝ) ≤ 1/(K:ℝ) := by
    apply (div_le_div_iff₀ RP KR).mpr
    simpa using weak
  have tiny : 1/(K:ℝ) < eps := (div_lt_iff₀ KR).mpr ek
  change dist ((a n:ℝ)/(P:ℝ)) 0 < eps
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg lower RP.le)]
  exact small.trans_lt tiny

#print axioms arbitrary_record_prefix_bound
#print axioms tendsto_record_div_prime_prefix
end WilsonOneSided
