import Mathlib

namespace Erdos132.ResiduePopulation

open Finset
open scoped BigOperators

/-- The sum of the lower bounds over all nonzero signed residue differences
already rules out t≤p without a separate Cauchy inequality. -/
theorem extra_mass {p t energy : ℕ} (hp : 3 ≤ p)
    (bound : energy + (p-1)*(p+2) ≤ t^2) : p+1 ≤ t := by
  by_contra! lt
  have le : t ≤ p := by omega
  have square : t^2 ≤ p^2 := Nat.pow_le_pow_left le 2
  have hp1 : 1 ≤ p := by omega
  zify [hp1] at bound square hp
  nlinarith

/-- In the borderline case the extra populations are 2 at one digit and 1
at all others. The square deviation from the all-ones vector is at most 1. -/
theorem borderline {p : ℕ} (e : Fin p → ℕ)
    (total : ∑ i, e i = p+1) (energy : ∑ i, (e i)^2 ≤ p+3) :
    ∃ i, e i = 2 ∧ ∀ j, j ≠ i → e j = 1 := by
  classical
  have many : ∃ i, 2 ≤ e i := by
    by_contra! small
    have upper : ∑ i, e i ≤ ∑ _i : Fin p, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      have := small i
      omega
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at upper
    omega
  obtain ⟨i, hi⟩ := many
  let d (j : Fin p) : ℤ := (e j : ℤ)-1
  have tz : ∑ j, (e j : ℤ) = (p : ℤ)+1 := by exact_mod_cast total
  have ez : ∑ j, (e j : ℤ)^2 ≤ (p : ℤ)+3 := by exact_mod_cast energy
  have mass : ∑ j, (d j)^2 ≤ 1 := by
    have identity : ∑ j, (d j)^2 =
        (∑ j, (e j : ℤ)^2) - 2*(∑ j, (e j : ℤ))+(p : ℤ) := by
      calc
        _ = ∑ j, ((e j : ℤ)^2-2*(e j : ℤ)+1) := by
          apply sum_congr rfl
          intro j _
          dsimp [d]
          ring
        _ = _ := by simp [sum_add_distrib, sum_sub_distrib, mul_sum]
    rw [identity]
    linarith
  have lone (j : Fin p) : (d j)^2 ≤ ∑ k, (d k)^2 :=
    single_le_sum (fun k _ => sq_nonneg (d k)) (mem_univ j)
  have dpi : (1 : ℤ) ≤ d i := by dsimp [d]; omega
  have di : d i = 1 := by nlinarith [lone i, sq_nonneg (d i-1)]
  refine ⟨i, ?_, ?_⟩
  · unfold d at di
    omega
  · intro j ne
    have pair : ({i,j} : Finset (Fin p)) ⊆ univ := subset_univ _
    have compare := sum_le_sum_of_subset_of_nonneg pair (f := fun k => (d k)^2)
      (fun k _ _ => sq_nonneg (d k))
    have zero : (d j)^2 ≤ 0 := by
      simp [Ne.symm ne, ne, di] at compare
      linarith
    have dj : d j = 0 := by nlinarith [sq_nonneg (d j)]
    unfold d at dj
    omega

/-- When every root fiber has one or two sites, one signed group cannot
contain two abundant physical colors. -/
theorem one_label_of_binary_sizes {p t C n : ℕ} (pop : n=p+t)
    (tbound : t≤p) (corr : C≤t) : p+2*t+C < 2*(n+1) := by omega

/-- Apply the strict copy bound after the unique borderline has independently
been excluded by a diameter triangle and a vertex-disjoint diameter. -/
theorem population {p t energy n : ℕ} (large : 3≤p) (pop : n=p+t)
    (energyBound : energy+(p-1)*(p+2)≤t^2) (off : t≠p+1) :
    2*p+2≤n := by
  have := extra_mass large energyBound
  omega

#print axioms extra_mass
#print axioms borderline
#print axioms one_label_of_binary_sizes
#print axioms population

end Erdos132.ResiduePopulation
