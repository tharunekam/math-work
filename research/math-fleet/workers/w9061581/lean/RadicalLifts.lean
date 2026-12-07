import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace A226014

/-- A subgroup whose order is coprime to the index of H lies in H. -/
theorem subgroup_le_of_card_coprime_index {G : Type*} [CommGroup G] [Finite G]
    (K H : Subgroup G) (h : (Nat.card K).Coprime H.index) : K ≤ H := by
  intro x hx
  let z : K := ⟨x, hx⟩
  let f : K →* G ⧸ H := (QuotientGroup.mk' H).comp K.subtype
  have hm : orderOf (f z) ∣ orderOf z := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have h1 := dvd_trans hm (orderOf_dvd_natCard z)
  have h2 : orderOf (f z) ∣ H.index := by
    rw [Subgroup.index_eq_card]
    exact orderOf_dvd_natCard _
  have he : f z = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h h1 h2)
  exact (QuotientGroup.eq_one_iff x).mp he

/-- Every preimage of an element of f(H) belongs to H if the kernel does. -/
theorem full_lifts_of_kernel {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (H : Subgroup G) (h : f.ker ≤ H) (x : G) :
    f x ∈ H.map f ↔ x ∈ H := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hker : y⁻¹ * x ∈ f.ker := by
      change f (y⁻¹ * x) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using H.mul_mem hy (h hker)
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The parity contribution of all 2k+1 lifts of y modulo the odd integer R. -/
theorem sum_odd_lifts (R y : ℕ) (hR : R % 2 = 1) (k : ℕ) :
    (∑ j ∈ Finset.range (2 * k + 1), (y + j * R) % 2) = k + y % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlen : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hs : y + (2 * k + 1 + 1) * R = (y + (2 * k + 1) * R) + R := by
      simp [Nat.add_mul, Nat.add_assoc]
      omega
    rw [hs]
    omega

theorem sum_odd_lifts_over_set (R : ℕ) (hR : R % 2 = 1) (s : Finset ℕ) (k : ℕ) :
    (∑ y ∈ s, ∑ j ∈ Finset.range (2 * k + 1), (y + j * R) % 2) =
      k * s.card + ∑ y ∈ s, y % 2 := by
  simp_rw [sum_odd_lifts R _ hR k]
  rw [Finset.sum_add_distrib]
  simp [Nat.mul_comm]

end A226014

#print axioms A226014.subgroup_le_of_card_coprime_index
#print axioms A226014.full_lifts_of_kernel
#print axioms A226014.sum_odd_lifts_over_set
