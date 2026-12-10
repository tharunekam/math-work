import Mathlib

open scoped BigOperators

namespace W57.MacroscopicFaceBudget

/-- Scalar part of the inherited matching and two collar estimates.
The planar collar and matching decomposition are inputs. -/
theorem collar_matching_split (n D r P mr mo md mx : ℝ)
    (hD : 0 ≤ D) (hr : 1 ≤ r) (hP0 : 0 ≤ P)
    (hP : P ≤ (220/7)*D)
    (hm : n < 12*(mr+mo+mx)) (hx : mx ≤ P)
    (hloss : mo-md ≤ 14*r*P+21*r*D) :
    n/12-500*r*D < mr+md := by
  have hr0 : 0 ≤ r := by linarith
  have hPr : P ≤ r*P := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) hP0]
  have hrP := mul_le_mul_of_nonneg_left hP hr0
  have hrD : 0 ≤ r*D := mul_nonneg hr0 hD
  nlinarith

/-- Explicit macroscopic dichotomy at radius D/100000. -/
theorem macroscopic_dichotomy (n D r mr md : ℝ)
    (hn : D^2/2 ≤ n) (hr : r = D/100000)
    (h : n/12-500*r*D < mr+md) :
    n/48 < mr ∨ n/48 < md := by
  subst r
  by_contra! hh
  nlinarith [sq_nonneg D]

/-- The r/4 square containing chosen endpoints, enlarged by a short edge,
fits in the radius-r/2 disk (the factor 5/14 bounds sqrt(2)/4). -/
theorem whole_edge_disk (r a : ℝ) (hr : 8 ≤ r) (ha : a ≤ 21/20) :
    (5/14)*r+a < r/2 := by
  linarith

/-- For independent face replacements, apply the strict exchange inequality
only to faces of positive net gain. All geometric shielding is an input. -/
theorem positive_face_budget {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q f : ι → ℤ) (c : ℤ)
    (h : ∀ t : Finset ι, t ⊆ s → (∑ i ∈ t, (q i-f i)) < c) :
    (∑ i ∈ s, max 0 (q i-f i)) < c := by
  classical
  let t := s.filter (fun i => 0 < q i-f i)
  have ht : t ⊆ s := Finset.filter_subset _ _
  have H := h t ht
  have heq : (∑ i ∈ s, max 0 (q i-f i)) = ∑ i ∈ t, (q i-f i) := by
    dsimp [t]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hh : 0 < q i-f i
    · rw [max_eq_right (le_of_lt hh), if_pos hh]
    · rw [max_eq_left (le_of_not_gt hh), if_neg hh]
  rw [heq]
  exact H

#print axioms collar_matching_split
#print axioms macroscopic_dichotomy
#print axioms whole_edge_disk
#print axioms positive_face_budget

end W57.MacroscopicFaceBudget
