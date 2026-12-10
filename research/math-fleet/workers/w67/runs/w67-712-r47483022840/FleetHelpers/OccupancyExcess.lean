import Mathlib

/-! Coordinatewise positive excess is the complete incidence invariant for
competing occupancy children. This module isolates the exact finite algebra
used in the repeated-fibre lower construction. -/

namespace FleetHelpers.OccupancyExcess

def excess {ι : Type*} (a c : ι → ℕ) (i : ι) : ℕ := c i - a i

def deficit {ι : Type*} (a c : ι → ℕ) (i : ι) : ℕ := a i - c i

theorem coordinate_incidence (a c e : ℕ) :
    c ≤ a + e ↔ c - a ≤ e := by
  omega

theorem parent_incidence {ι : Type*} (a c e : ι → ℕ) :
    (∀ i, c i ≤ a i + e i) ↔ (∀ i, excess a c i ≤ e i) := by
  constructor
  · intro h i
    exact (coordinate_incidence (a i) (c i) (e i)).mp (h i)
  · intro h i
    exact (coordinate_incidence (a i) (c i) (e i)).mpr (h i)

theorem parent_incidence_congr {ι : Type*} (a c d e : ι → ℕ)
    (h : excess a c = excess a d) :
    (∀ i, c i ≤ a i + e i) ↔ (∀ i, d i ≤ a i + e i) := by
  rw [parent_incidence, parent_incidence, h]

theorem balance_at {ι : Type*} (a c : ι → ℕ) (i : ι) :
    c i + deficit a c i = a i + excess a c i := by
  unfold deficit excess
  omega

theorem reconstruct_at {ι : Type*} (a c : ι → ℕ) (i : ι) :
    a i + excess a c i - deficit a c i = c i := by
  unfold deficit excess
  omega

theorem decode_at (a u d : ℕ) (hd : d ≤ a) (hdisjoint : u = 0 ∨ d = 0) :
    (a + u - d) - a = u ∧ a - (a + u - d) = d := by
  rcases hdisjoint with h | h <;> omega

open scoped BigOperators

theorem balanced_mass {ι : Type*} (s : Finset ι) (a c : ι → ℕ)
    (h : (∑ i ∈ s, a i) = ∑ i ∈ s, c i) :
    (∑ i ∈ s, excess a c i) = ∑ i ∈ s, deficit a c i := by
  have h' : (∑ i ∈ s, (c i + deficit a c i)) =
      ∑ i ∈ s, (a i + excess a c i) :=
    Finset.sum_congr rfl (fun i _ => balance_at a c i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h'
  omega

theorem maximal_excess_unique {ι : Type*} (s : Finset ι) (u e : ι → ℕ)
    (hle : ∀ i ∈ s, u i ≤ e i)
    (hsum : (∑ i ∈ s, u i) = ∑ i ∈ s, e i) :
    ∀ i ∈ s, u i = e i := by
  have hdiff : (∑ i ∈ s, (e i - u i)) + (∑ i ∈ s, u i) =
      ∑ i ∈ s, e i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (hle i hi))
  have hz : (∑ i ∈ s, (e i - u i)) = 0 := by omega
  intro i hi
  have hb : e i - u i ≤ ∑ j ∈ s, (e j - u j) :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (e j - u j)) hi
  have hpoint := hle i hi
  omega

end FleetHelpers.OccupancyExcess
