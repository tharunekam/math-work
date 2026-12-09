import Mathlib
import Mathlib.Algebra.BigOperators.Associated

namespace WilsonCRT
open Finset

/-- Congruences at distinct prime coordinates combine modulo the product.
Natural subtraction is taken in the direction fixed by the endpoint order. -/
theorem modEq_prime_product (S : Finset ℕ) (prime : ∀ p ∈ S,p.Prime)
    {u v : ℕ} (localEq : ∀ p ∈ S,u ≡ v [MOD p]) :
    u ≡ v [MOD (∏ p ∈ S,p)] := by
  have allprime (p : ℕ) (hp : p∈S) : Prime p := Nat.prime_iff.mp (prime p hp)
  rcases le_total u v with h | h
  · apply (Nat.modEq_iff_dvd' h).mpr
    exact Finset.prod_primes_dvd _ allprime fun p hp => (Nat.modEq_iff_dvd' h).mp (localEq p hp)
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' h).mpr
    exact Finset.prod_primes_dvd _ allprime fun p hp => (Nat.modEq_iff_dvd' h).mp (localEq p hp).symm

/-- Every consecutive-product root in the fundamental interval is represented
by a subset of the negative CRT idempotents. Coefficients can be computed
outside the kernel and supplied with their diagonal and off-diagonal checks. -/
theorem pronic_root_subset_sum (S : Finset ℕ) (prime : ∀ p ∈ S,p.Prime)
    (c : ℕ → ℕ) (diagonal : ∀ p ∈ S,p ∣ c p+1)
    (off : ∀ p ∈ S,∀ q ∈ S,q≠p → p ∣ c q) {m : ℕ}
    (upper : m < ∏ p ∈ S,p) (root : ∀ p ∈ S,p ∣ m*(m+1)) :
    ∃ T ⊆ S,m=(∑ q ∈ T,c q)%(∏ p ∈ S,p) := by
  classical
  let T := S.filter fun p => p ∣ m+1
  have subset : T ⊆ S := Finset.filter_subset _ _
  have coord (p : ℕ) (hp : p∈S) : m ≡ (∑ q ∈ T,c q) [MOD p] := by
    by_cases ht : p∈T
    · have eraseDiv : p ∣ ∑ q ∈ T.erase p,c q := by
        apply Finset.dvd_sum
        intro q hq
        exact off p hp q (subset (Finset.mem_of_mem_erase hq)) (Finset.mem_erase.mp hq).1
      have split : c p+(∑ q ∈ T.erase p,c q)=∑ q ∈ T,c q := by
        rw [←Finset.sum_insert (Finset.notMem_erase p T),Finset.insert_erase ht]
      have agrees : m ≡ c p [MOD p] :=
        Nat.ModEq.add_right_cancel' 1
          ((Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp ht).2).trans
            (Nat.modEq_zero_iff_dvd.mpr (diagonal p hp)).symm)
      rw [←split]
      exact agrees.trans ((Nat.add_modEq_left_iff).mpr eraseDiv).symm
    · have notSucc : ¬p ∣ m+1 := fun h => ht (Finset.mem_filter.mpr ⟨hp,h⟩)
      have onM := ((prime p hp).dvd_mul.mp (root p hp)).resolve_right notSucc
      have sumDiv : p ∣ ∑ q ∈ T,c q := by
        apply Finset.dvd_sum
        intro q hq
        exact off p hp q (subset hq) (fun eq => ht (eq ▸ hq))
      exact (Nat.modEq_zero_iff_dvd.mpr onM).trans (Nat.modEq_zero_iff_dvd.mpr sumDiv).symm
  have combined := modEq_prime_product S prime coord
  change m%(∏ p ∈ S,p)=(∑ q ∈ T,c q)%(∏ p ∈ S,p) at combined
  rw [Nat.mod_eq_of_lt upper] at combined
  exact ⟨T,subset,combined⟩

#print axioms modEq_prime_product
#print axioms pronic_root_subset_sum
end WilsonCRT
#print "W9061635_GENERIC_AUDIT_e9deb23b773d0facce8376557640b8f0"
#print axioms _root_.WilsonCRT.modEq_prime_product
#print axioms _root_.WilsonCRT.pronic_root_subset_sum
