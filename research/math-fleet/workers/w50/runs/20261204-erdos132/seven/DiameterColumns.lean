import PlanarGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace Erdos132.Seven

open Erdos132.PlanarGram

/-- Two different ordinates at equal squared vertical distance from t are
reflections of one another about t. One of them lies strictly above t. -/
theorem central_ordinates {p q t : ℝ} (hne : p ≠ q)
    (he : (p-t)^2 = (q-t)^2) : p+q = 2*t ∧ (t < p ∨ t < q) := by
  have hf : (p-q)*(p+q-2*t) = 0 := by nlinarith only [he]
  have hs := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne)
  constructor
  · linarith
  · by_contra! h
    exact hne (by linarith)

/-- Suppose U,V are on one vertical line, with reflected ordinates ±t,
and P,Q are distinct sites in a common second column. If U has diameter
edges to both P and Q, then at least one distance from V exceeds that
diameter. All distance hypotheses are in the ambient Euclidean plane. -/
theorem no_two_central_diameter_edges (U V P Q : Plane) {t D : ℝ}
    (ht : 0 < t) (hx : U 0 = V 0) (hyU : U 1 = t) (hyV : V 1 = -t)
    (hcol : P 0 = Q 0) (hne : P ≠ Q)
    (hP : sqDist P U = D) (hQ : sqDist Q U = D)
    (bP : sqDist P V ≤ D) (bQ : sqDist Q V ≤ D) : False := by
  have hne_y : P 1 ≠ Q 1 := by
    intro he
    apply hne
    ext i
    fin_cases i
    · exact hcol
    · exact he
  simp only [sqDist_coords, ← hx, hyU, hyV, ← hcol] at hP hQ bP bQ
  have hs : (P 1 - t)^2 = (Q 1 - t)^2 := by linarith only [hP,hQ]
  obtain ⟨_,h | h⟩ := central_ordinates hne_y hs
  · have hprod := mul_pos ht (ht.trans h)
    nlinarith only [hprod,bP,hP]
  · have hprod := mul_pos ht (ht.trans h)
    nlinarith only [hprod,bQ,hQ]

/-- The two allowed squared distances A,B to anchors at (±h,k)
restrict the first coordinate to at most three columns. The identities
are kept denominator-free. -/
theorem three_column_code (L R Z : Plane) {h k A B : ℝ} (hh : 0 < h)
    (hL : L 0 = -h) (hR : R 0 = h) (hyL : L 1 = k) (hyR : R 1 = k)
    (dL : sqDist Z L = A ∨ sqDist Z L = B)
    (dR : sqDist Z R = A ∨ sqDist Z R = B) :
    Z 0 = 0 ∨ 4*h*Z 0 = A-B ∨ 4*h*Z 0 = B-A := by
  have diff : sqDist Z L - sqDist Z R = 4*h*Z 0 := by
    simp only [sqDist_coords,hL,hR,hyL,hyR]
    ring
  have middle (he : sqDist Z L = sqDist Z R) : Z 0 = 0 := by
    have hz : (4*h)*(Z 0) = 0 := by linarith only [diff,he]
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  rcases dL with l | l <;> rcases dR with r | r
  · exact Or.inl (middle (l.trans r.symm))
  · right; left; linarith only [diff,l,r]
  · right; right; linarith only [diff,l,r]
  · exact Or.inl (middle (l.trans r.symm))

end Erdos132.Seven

#print axioms Erdos132.Seven.central_ordinates
#print axioms Erdos132.Seven.no_two_central_diameter_edges
#print axioms Erdos132.Seven.three_column_code
