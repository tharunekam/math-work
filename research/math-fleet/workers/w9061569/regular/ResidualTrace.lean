import Mathlib

open scoped BigOperators
namespace Erdos552

private theorem residual_square_ge_self (x : ℤ) : x ≤ x^2 := by
  by_cases hx : x ≤ 0
  · exact le_trans hx (sq_nonneg x)
  · have h1 : 1 ≤ x := by omega
    have h := mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ x - 1 by omega)
    nlinarith only [h]

private theorem residual_square_ge_neg (x : ℤ) : -x ≤ x^2 := by
  have h := residual_square_ge_self (-x)
  simpa using h

/-- The other coordinates must pay for a coordinate's signed mass. -/
theorem residual_coordinate_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℤ) (hz : ∑ i, z i = 0) (a : ι) :
    (z a)^2 + z a ≤ ∑ i, (z i)^2 ∧
    (z a)^2 - z a ≤ ∑ i, (z i)^2 := by
  classical
  have hs : (∑ i ∈ Finset.univ.erase a, z i) + z a = 0 :=
    (Finset.sum_erase_add Finset.univ z (Finset.mem_univ a)).trans hz
  have he : (∑ i ∈ Finset.univ.erase a, (z i)^2) + (z a)^2 = ∑ i, (z i)^2 :=
    Finset.sum_erase_add Finset.univ (fun i => (z i)^2) (Finset.mem_univ a)
  have hp : (∑ i ∈ Finset.univ.erase a, z i) ≤ ∑ i ∈ Finset.univ.erase a, (z i)^2 :=
    Finset.sum_le_sum (fun i _ => residual_square_ge_self (z i))
  have hm : (∑ i ∈ Finset.univ.erase a, -z i) ≤ ∑ i ∈ Finset.univ.erase a, (z i)^2 :=
    Finset.sum_le_sum (fun i _ => residual_square_ge_neg (z i))
  rw [Finset.sum_neg_distrib] at hm
  constructor <;> linarith only [hs, he, hp, hm]

/-- Energy four forces every residual entry to be a unit or zero. -/
theorem residual_energy_four_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℤ) (hz : ∑ i, z i = 0) (hE : ∑ i, (z i)^2 = 4) (a : ι) :
    -1 ≤ z a ∧ z a ≤ 1 := by
  obtain ⟨hp, hm⟩ := residual_coordinate_budget z hz a
  rw [hE] at hp hm
  constructor
  · by_contra! h
    have h2 : z a ≤ -2 := by omega
    have h3 := mul_nonneg_of_nonpos_of_nonpos
      (show z a - 2 ≤ 0 by omega) (show z a + 2 ≤ 0 by omega)
    nlinarith only [h2, h3, hm]
  · by_contra! h
    have h2 : 2 ≤ z a := by omega
    have h3 := mul_nonneg (show 0 ≤ z a - 2 by omega) (show 0 ≤ z a + 2 by omega)
    nlinarith only [h2, h3, hp]

/-- Energy four consists of exactly two positive and two negative units. -/
theorem residual_energy_four_two_each {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℤ) (hz : ∑ i, z i = 0) (hE : ∑ i, (z i)^2 = 4) :
    (∑ i, if z i = 1 then (1 : ℤ) else 0) = 2 ∧
    (∑ i, if z i = -1 then (1 : ℤ) else 0) = 2 := by
  have hunit (i : ι) : z i = -1 ∨ z i = 0 ∨ z i = 1 := by
    obtain ⟨hlo, hhi⟩ := residual_energy_four_unit z hz hE i
    omega
  let p : ι → ℤ := fun i => if z i = 1 then 1 else 0
  let m : ι → ℤ := fun i => if z i = -1 then 1 else 0
  have h1 (i : ι) : p i - m i = z i := by
    rcases hunit i with h | h | h <;> simp [p, m, h]
  have h2 (i : ι) : p i + m i = (z i)^2 := by
    rcases hunit i with h | h | h <;> norm_num [p, m, h]
  have hs : (∑ i, p i) - (∑ i, m i) = 0 := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ i, (p i - m i)) = ∑ i, z i := Finset.sum_congr rfl (fun i _ => h1 i)
      _ = 0 := hz
  have he : (∑ i, p i) + (∑ i, m i) = 4 := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i, (p i + m i)) = ∑ i, (z i)^2 := Finset.sum_congr rfl (fun i _ => h2 i)
      _ = 4 := hE
  change (∑ i, p i) = 2 ∧ (∑ i, m i) = 2
  constructor <;> omega

/-- Energy six allows coefficients of magnitude at most two. -/
theorem residual_energy_six_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℤ) (hz : ∑ i, z i = 0) (hE : ∑ i, (z i)^2 = 6) (a : ι) :
    -2 ≤ z a ∧ z a ≤ 2 := by
  obtain ⟨hp, hm⟩ := residual_coordinate_budget z hz a
  rw [hE] at hp hm
  constructor
  · by_contra! h
    have h2 : z a ≤ -3 := by omega
    have h3 := mul_nonneg_of_nonpos_of_nonpos
      (show z a - 3 ≤ 0 by omega) (show z a + 3 ≤ 0 by omega)
    nlinarith only [h2, h3, hm]
  · by_contra! h
    have h2 : 3 ≤ z a := by omega
    have h3 := mul_nonneg (show 0 ≤ z a - 3 by omega) (show 0 ≤ z a + 3 by omega)
    nlinarith only [h2, h3, hp]

/-- Two roots commuting with a common Gram operator agree on every Krylov iterate
    of any vector on which their prescribed images agree. -/
theorem residual_krylov_iterate {V : Type*}
    (P R T : V → V)
    (hR : ∀ x, R (P x) = P (R x))
    (hT : ∀ x, T (P x) = P (T x))
    (x : V) (hx : R x = T x) (j : ℕ) :
    R (P^[j] x) = T (P^[j] x) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
      rw [Function.iterate_succ_apply', hR, hT, ih]

/-- The opposite centered root of a regular factor has trace twice the degree
    minus the factor trace. In particular a nonzero proper loop count cannot
    become zero by changing every nonprincipal sign. -/
theorem residual_opposite_trace (k t : ℤ) (hk : 0 < k)
    (ht : 0 < t) (hlt : t < 2*k) : t ≠ 0 ∧ 2*k-t ≠ 0 := by
  omega

end Erdos552

#print axioms Erdos552.residual_coordinate_budget
#print axioms Erdos552.residual_energy_four_unit
#print axioms Erdos552.residual_energy_four_two_each
#print axioms Erdos552.residual_energy_six_bound
#print axioms Erdos552.residual_krylov_iterate
#print axioms Erdos552.residual_opposite_trace
