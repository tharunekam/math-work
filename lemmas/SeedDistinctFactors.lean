import SeedPrimeFactorRows
import Mathlib.Data.Nat.Squarefree

/-! The actual half-seed divides the marked number. Its prime factors then
occur without repetition, so the deficit bounds transfer to finite prime sets. -/
namespace SeedDistinctFactors

open SeedPrimeFactorRows (half rows)

theorem squarefree {m n : ℕ} (pos : 0<m) (divides : half m∣n)
    (unique : ∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=53) : Squarefree (half m) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have pd : p∣half m := (Nat.dvd_mul_right p p).trans hsq
  have twice := SeedPrimeFactorRows.twice m
  have mod4 : 53^m%4=1 := by
    simpa only [Nat.ModEq,one_pow,Nat.mod_eq_of_lt (by decide : 1<4)] using
      (show (53 : ℕ) ≡ 1 [MOD 4] by decide).pow m
  have n2 : p≠2 := by
    intro e
    subst p
    omega
  have n53 := (unique p).mp ⟨hp,n2,by simpa only [pow_two] using hsq.trans divides⟩
  subst p
  have pw : 53∣53^m := by
    simpa only [Nat.pow_one] using (Nat.pow_dvd_pow 53 (show 1≤m by omega))
  have all : 53∣53^m+1 := by rw [← twice]; exact pd.trans (Nat.dvd_mul_left _ _)
  have one := (Nat.dvd_add_right pw).mp all
  exact (by decide : ¬53∣1) one

/-- The prime-factor rows sum the actual distinct primes once each. -/
theorem sum_eq {m : ℕ} (sf : Squarefree (half m)) :
    ((rows m).map Prod.snd).sum = ∑ q ∈ (half m).primeFactors, (q+1).factorization 53 := by
  rw [← Nat.toFinset_factors, List.sum_toFinset _ sf.nodup_primeFactorsList]
  simp [SeedPrimeFactorRows.rows, List.map_map, Function.comp_def]

/-- Relative to any complete set of donor primes, remove the half-seed's
actual prime divisors to obtain the corresponding lower bound on the remainder. -/
theorem outside {m g e : ℕ} {T : Finset ℕ} (sf : Squarefree (half m))
    (contains : (half m).primeFactors ⊆ T)
    (balance : ∑ q ∈ T, (q+1).factorization 53 = e)
    (component : m≤e) (deficit : ((rows m).map Prod.snd).sum+g≤m) :
    e-m+g ≤ ∑ q ∈ T \ (half m).primeFactors, (q+1).factorization 53 := by
  rw [sum_eq sf] at deficit
  have split := Finset.sum_sdiff contains (f := fun q : ℕ => (q+1).factorization 53)
  rw [balance] at split
  omega

end SeedDistinctFactors

