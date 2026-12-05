import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DurerFleet

open InnerProductGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def det (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

def OpenCone (u v : Plane) : Set Plane :=
  {x | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • u + t • v}

private lemma det_left_mix (s t : ℝ) (u v w : Plane) :
    det (s • u + t • v) w = s * det u w + t * det v w := by
  change (s * u 0 + t * v 0) * w 1 - (s * u 1 + t * v 1) * w 0 = _
  unfold det
  ring

lemma det_right_mix (s t : ℝ) (u v w : Plane) :
    det u (s • v + t • w) = s * det u v + t * det u w := by
  change u 0 * (s * v 1 + t * w 1) - u 1 * (s * v 0 + t * w 0) = _
  unfold det
  ring

lemma det_self (u : Plane) : det u u = 0 := by unfold det; ring

private lemma angle_split {u x v : Plane} (hx : x ≠ 0) (h : x ∈ OpenCone u v) :
    angle u v = angle u x + angle x v := by
  obtain ⟨s, t, hs, ht, h⟩ := h
  apply angle_eq_angle_add_add_angle_add_of_mem_span hx
  rw [Submodule.mem_span_pair]
  exact ⟨⟨s, hs.le⟩, ⟨t, ht.le⟩, by change s • u + t • v = x; exact h.symm⟩

private lemma opposite_mem {x a b : Plane} (hab : 0 < det a b)
    (hbx : 0 < det b x) (hxa : 0 < det x a) : -x ∈ OpenCone a b := by
  refine ⟨det b x / det a b, det x a / det a b, div_pos hbx hab, div_pos hxa hab, ?_⟩
  ext i
  change -x i = det b x / det a b * a i + det x a / det a b * b i
  field_simp [ne_of_gt hab]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl <;> unfold det <;> ring

private lemma angle_pos_of_det_pos {u v : Plane} (h : 0 < det u v) : 0 < angle u v := by
  apply lt_of_le_of_ne (angle_nonneg u v)
  intro heq
  obtain ⟨_, s, _, rfl⟩ := angle_eq_zero_iff.mp heq.symm
  change 0 < u 0 * (s * u 1) - u 1 * (s * u 0) at h
  linarith only [show u 0 * (s * u 1) - u 1 * (s * u 0) = 0 by ring, h]

/-- Two leaves on adjacent sides of the base face have disjoint open sectors
at their common vertex whenever the three consecutive angles use at most a full turn. -/
theorem openCone_disjoint_of_angle_sum (l a b r : Plane)
    (hla : 0 < det l a) (hab : 0 < det a b) (hbr : 0 < det b r)
    (hsum : angle l a + angle a b + angle b r ≤ 2 * Real.pi) :
    Disjoint (OpenCone l a) (OpenCone b r) := by
  apply Set.disjoint_left.mpr
  intro x hleft hright
  obtain ⟨s, t, hs, ht, heq⟩ := hleft
  obtain ⟨p, q, hp, hq, hfr⟩ := hright
  have hxa : 0 < det x a := by
    rw [heq, det_left_mix, det_self, mul_zero, add_zero]
    exact mul_pos hs hla
  have hlx : 0 < det l x := by
    rw [heq, det_right_mix, det_self, mul_zero, zero_add]
    exact mul_pos ht hla
  have hbx : 0 < det b x := by
    rw [hfr, det_right_mix, det_self, mul_zero, zero_add]
    exact mul_pos hq hbr
  have hx : x ≠ 0 := by
    intro h
    rw [h] at hlx
    simp [det] at hlx
  have h₁ := angle_split hx (show x ∈ OpenCone l a from ⟨s, t, hs, ht, heq⟩)
  have h₂ := angle_split (neg_ne_zero.mpr hx) (opposite_mem hab hbx hxa)
  have h₃ := angle_split hx (show x ∈ OpenCone b r from ⟨p, q, hp, hq, hfr⟩)
  rw [angle_neg_right, angle_neg_left, angle_comm a x, angle_comm x b] at h₂
  linarith [angle_pos_of_det_pos hlx, angle_nonneg x r]

end DurerFleet
