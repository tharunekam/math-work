import WitegTerminalCap
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace WitegTerminalLeaf
open WitegTerminalCap

private theorem cap_one {p : ℕ} (h : 1<p) : 1 ≤ cap p := by
  have hq : (1:ℚ)<p := by exact_mod_cast h
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  linarith

private theorem caps_nonneg {xs : List ℕ} (valid : ∀ p∈xs, 1<p) : 0 ≤ caps xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons p ps ih =>
    exact mul_nonneg (zero_le_one.trans (cap_one (valid p (by simp))))
      (ih (fun q hq => valid q (by simp [hq])))

private theorem caps_map (xs : List ℕ) : caps xs = (xs.map cap).prod := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [caps,ih]

private theorem mass_map (xs : List ℕ) : mass xs = (xs.map cost).sum := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [mass,ih]

/-- Extra copies in an enumerated list can only increase its positive cap. -/
private theorem distinct_caps_le_list (xs : List ℕ) (valid : ∀ p∈xs, 1<p) :
    (∏ p ∈ xs.toFinset, cap p) ≤ caps xs := by
  induction xs with
  | nil => simp [caps]
  | cons p ps ih =>
    have vt (q) (hq : q ∈ ps) := valid q (List.mem_cons_of_mem p hq)
    have hp := cap_one (valid p (by simp))
    by_cases mem : p ∈ ps
    · rw [List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr mem)]
      exact (ih vt).trans (le_mul_of_one_le_left (caps_nonneg vt) hp)
    · rw [List.toFinset_cons, Finset.prod_insert (fun h => mem (List.mem_toFinset.mp h))]
      exact mul_le_mul_of_nonneg_left (ih vt) (zero_le_one.trans hp)

/-- Finite donor membership and an omitted mass bound imply the actual terminal
upper multiplier, independently of the order or repeated entries in the catalog. -/
theorem bound {actual : Finset ℕ} {possible : List ℕ} {D : ℚ}
    (actual_valid : ∀ p∈actual, 1<p) (possible_valid : ∀ p∈possible, 1<p)
    (budget : ∑ p ∈ actual \ possible.toFinset, cost p ≤ D) (small : D<1) :
    (∏ p ∈ actual, cap p) ≤ caps possible * (1/(1-D)) := by
  classical
  let known := actual ∩ possible.toFinset
  let hidden := actual \ possible.toFinset
  have finite : (∏ p ∈ known, cap p) ≤ caps possible := by
    refine (Finset.prod_le_prod_of_subset_of_one_le (Finset.inter_subset_right)
      (fun p hp => zero_le_one.trans (cap_one (actual_valid p (Finset.mem_inter.mp hp).1)))
      (fun p hp _ => cap_one (possible_valid p (List.mem_toFinset.mp hp)))).trans
      (distinct_caps_le_list possible possible_valid)
  have om : (∏ p ∈ hidden, cap p) ≤ 1/(1-D) := by
    have valid (p) (hp : p∈hidden.toList) := actual_valid p
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hp)).1
    have bh : mass hidden.toList ≤ D := by
      simpa only [mass_map,Finset.sum_map_toList] using budget
    simpa only [caps_map,Finset.prod_map_toList] using omitted_product valid bh small
  rw [← Finset.prod_inter_mul_prod_sdiff actual possible.toFinset cap]
  exact mul_le_mul finite om (Finset.prod_nonneg (fun p hp => zero_le_one.trans
    (cap_one (actual_valid p (Finset.mem_sdiff.mp hp).1)))) (caps_nonneg possible_valid)

/-- An actual terminal outside the lower-filtered list is outside the numeric
catalog whenever all pending donor primes are at least the effective lower bound. -/
theorem absent_beyond_floor {p L : ℕ} {catalog : List ℕ} (large : L≤p)
    (miss : p ∉ (catalog.filter (fun q => decide (L≤q))).toFinset) : p ∉ catalog := by
  intro mem
  exact miss (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem,decide_eq_true large⟩))

#print axioms cap_one
#print axioms caps_nonneg
#print axioms caps_map
#print axioms mass_map
#print axioms distinct_caps_le_list
#print axioms bound
#print axioms absent_beyond_floor
end WitegTerminalLeaf
