module

public import BSDResearch.FinitePrimeKernels
public import BSDResearch.PrimaryTower
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

public section

namespace BSDResearch

variable {A : Type*} [AddCommGroup A]

/-- Compatible classes with exactly increasing p-power orders for a prime p. -/
def HasPowerTower (A : Type*) [AddCommGroup A] (p : ℕ) : Prop :=
  ∃ f : ℕ → A, (∀ i, p ^ (i + 1) • f i = 0 ∧ p ^ i • f i ≠ 0) ∧
    ∀ i, p • f (i + 1) = f i

private theorem exists_order_of_dvd (x : A) {d : ℕ}
    (hx : addOrderOf x ≠ 0) (hd : d ∣ addOrderOf x) :
    ∃ y : A, addOrderOf y = d := by
  refine ⟨(addOrderOf x / d) • x, ?_⟩
  have hq : addOrderOf x / d ≠ 0 := by
    intro hz
    exact hx ((Nat.div_mul_cancel hd).symm.trans (by rw [hz, Nat.zero_mul]))
  rw [addOrderOf_nsmul_of_dvd hq (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd hx]

/-- An element of finite order contributes to the p-kernel for every prime
dividing its order, by passing to an element inside its own cyclic subgroup. -/
private theorem exists_nonzero_killed_of_primeFactor (x : A) (hx : addOrderOf x ≠ 0)
    {p : ℕ} (hp : p ∈ (addOrderOf x).primeFactors) :
    ∃ y : A, p • y = 0 ∧ y ≠ 0 := by
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨y, hy⟩ := exists_order_of_dvd x hx (Nat.dvd_of_mem_primeFactors hp)
  exact ⟨y, addOrderOf_eq_prime_iff.mp hy⟩

/-- For a torsion abelian group with finite prime kernels there are exactly
two obstructions to finiteness: infinite prime support, or a compatible tower
at a single prime. -/
theorem finite_iff_finite_prime_support_and_no_tower
    (torsion : ∀ x : A, addOrderOf x ≠ 0)
    (finiteKernels : ∀ p : ℕ, p.Prime → {x : A | p • x = 0}.Finite) :
    Finite A ↔ ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      (∀ p : ℕ, p.Prime → (∃ x : A, p • x = 0 ∧ x ≠ 0) → p ∈ S) ∧
      ∀ p ∈ S, ¬ HasPowerTower A p := by
  classical
  constructor
  · intro hA
    letI := hA
    refine ⟨(Nat.card A).primeFactors, fun _ h => Nat.prime_of_mem_primeFactors h, ?_, ?_⟩
    · rintro p hp ⟨x, hx, hne⟩
      letI : Fact p.Prime := ⟨hp⟩
      have ho : addOrderOf x = p := addOrderOf_eq_prime hx hne
      exact hp.mem_primeFactors (ho ▸ addOrderOf_dvd_natCard x) Nat.card_pos.ne'
    · intro p h
      exact (finite_primary_iff_no_compatible_power_tower p
        (finiteKernels p (Nat.prime_of_mem_primeFactors h))).1 inferInstance
  · rintro ⟨S, primes, support, noTower⟩
    have limits (p : ℕ) (h : p ∈ S) :
        ∃ B : ℕ, ∀ n : ℕ, ∀ y : A, p ^ n • y = 0 → p ^ B • y = 0 := by
      by_contra hu
      exact noTower p h (exists_compatible_power_tower p (finiteKernels p (primes p h)) hu)
    let b (p : ℕ) := if h : p ∈ S then (limits p h).choose else 0
    have bound (p : ℕ) (h : p ∈ S) :
        ∀ n : ℕ, ∀ y : A, p ^ n • y = 0 → p ^ b p • y = 0 := by
      simpa only [b, dif_pos h] using (limits p h).choose_spec
    apply (finite_iff_uniform_annihilator finiteKernels).2
    refine ⟨∏ p ∈ S, p ^ b p, Finset.prod_pos (fun p h => pow_pos (primes p h).pos _), ?_⟩
    intro x
    have inside : (addOrderOf x).primeFactors ⊆ S := fun p h =>
      support p (Nat.prime_of_mem_primeFactors h) (exists_nonzero_killed_of_primeFactor x (torsion x) h)
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    calc
      addOrderOf x = ∏ p ∈ (addOrderOf x).primeFactors, p ^ (addOrderOf x).factorization p :=
        Nat.prod_primeFactors_pow_factorization (torsion x)
      _ ∣ ∏ p ∈ (addOrderOf x).primeFactors, p ^ b p := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        obtain ⟨y, hy⟩ := exists_order_of_dvd x (torsion x) (Nat.ordProj_dvd (addOrderOf x) p)
        have orderY : addOrderOf y = p ^ (addOrderOf x).factorization p := hy
        have killed : p ^ (addOrderOf x).factorization p • y = 0 :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mp (orderY ▸ dvd_refl _)
        rw [← orderY]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (bound p (inside hp) _ _ killed)
      _ ∣ ∏ p ∈ S, p ^ b p := Finset.prod_dvd_prod_of_subset _ _ _ inside

end BSDResearch

#print axioms BSDResearch.finite_iff_finite_prime_support_and_no_tower
