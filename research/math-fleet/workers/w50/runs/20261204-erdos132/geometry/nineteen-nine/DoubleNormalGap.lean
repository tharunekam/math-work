import Mathlib

namespace Erdos132.DoubleNormalGap

abbrev Point := ℝ × ℝ

def sq (x y : Point) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

def projection (a b z : Point) : ℝ :=
  (z.1-a.1)*(b.1-a.1) + (z.2-a.2)*(b.2-a.2)

theorem cosine_identity (a b z : Point) :
    2 * projection a b z = sq a b + sq a z - sq b z := by
  unfold projection sq
  ring

theorem reverse_sq (a b : Point) : sq b a = sq a b := by
  unfold sq
  ring

/-- For a pair above the squared gap, every third site is in its open strip. -/
theorem strict_above_gap {a b z : Point} {D s : ℝ}
    (az_min : s ≤ sq a z) (bz_min : s ≤ sq b z)
    (az_max : sq a z ≤ D) (bz_max : sq b z ≤ D) (gap : D-s < sq a b) :
    0 < projection a b z ∧ 0 < projection b a z := by
  constructor
  · linarith [cosine_identity a b z]
  · linarith [cosine_identity b a z, reverse_sq a b]

/-- A witness outside the open strip of a second-rank edge supplies a
diameter and a short leg sharing a vertex. -/
theorem diameter_witness {a b z : Point} {D L : ℝ}
    (ab : sq a b = L) (az_pos : 0 < sq a z)
    (ranks : sq b z ≤ L ∨ sq b z = D) (outside : projection a b z ≤ 0) :
    sq b z = D ∧ sq a z ≤ D-L := by
  have h := cosine_identity a b z
  rcases ranks with hle | heq
  · exfalso
    linarith
  · exact ⟨heq, by linarith⟩

theorem equality_right_triangle {a b z : Point} {D L s : ℝ}
    (ab : sq a b = L) (az_pos : 0 < sq a z) (az_min : s ≤ sq a z)
    (ranks : sq b z ≤ L ∨ sq b z = D)
    (outside : projection a b z ≤ 0) (gap : D-L = s) :
    sq b z = D ∧ sq a z = s ∧ projection a b z = 0 := by
  obtain ⟨h, v⟩ := diameter_witness ab az_pos ranks outside
  exact ⟨h, by linarith, by linarith [cosine_identity a b z]⟩

#print axioms strict_above_gap
#print axioms diameter_witness
#print axioms equality_right_triangle

end Erdos132.DoubleNormalGap
