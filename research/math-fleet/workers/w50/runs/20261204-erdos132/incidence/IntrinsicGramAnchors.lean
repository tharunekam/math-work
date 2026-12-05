import PlanarGram
import Mathlib.Tactic.LinearCombination

namespace Erdos132.IntrinsicGramAnchors

open Erdos132.PlanarGram

/-- Four times the Gram determinant, expressed in terms of the three squared side lengths. -/
def discriminant (a b c : ℚ) : ℚ := 4*a*b - (a+b-c)^2

/-- Orthogonal coordinates constructed using only rational squared-distance differences. -/
def coordinates (a b c : ℚ) (mark : Plane → ℚ × ℚ) (x : Plane) : ℚ × ℚ :=
  (2*a*(mark x).2 - (a+b-c)*(mark x).1, (mark x).1)

noncomputable def gap (o u x y : Plane) : ℝ :=
  (sqDist x o - sqDist x u) - (sqDist y o - sqDist y u)

noncomputable def twiceGram (o u v : Plane) : ℝ := sqDist u o + sqDist v o - sqDist u v

private theorem gap_coords (o u x y : Plane) :
    gap o u x y = 2*((u 0-o 0)*(x 0-y 0)+(u 1-o 1)*(x 1-y 1)) := by
  simp only [gap, sqDist_coords]
  ring

private theorem twiceGram_coords (o u v : Plane) :
    twiceGram o u v = 2*((u 0-o 0)*(v 0-o 0)+(u 1-o 1)*(v 1-o 1)) := by
  simp only [twiceGram, sqDist_coords]
  ring

private theorem scalar_identity (u₀ u₁ v₀ v₁ x₀ x₁ : ℝ) :
    let a := u₀^2 + u₁^2
    let b := v₀^2 + v₁^2
    let h := 2*(u₀*v₀+u₁*v₁)
    let X := 2*(u₀*x₀+u₁*x₁)
    let Y := 2*(v₀*x₀+v₁*x₁)
    (2*a*Y-h*X)^2 + (4*a*b-h^2)*X^2 =
      4*a*(4*a*b-h^2)*(x₀^2+x₁^2) := by
  dsimp
  ring

theorem raw_identity (o u v x y : Plane) :
    (2*sqDist u o*gap o v x y-twiceGram o u v*gap o u x y)^2 +
      (4*sqDist u o*sqDist v o-(twiceGram o u v)^2)*(gap o u x y)^2 =
      4*sqDist u o*(4*sqDist u o*sqDist v o-(twiceGram o u v)^2)*sqDist x y := by
  rw [gap_coords o v x y, gap_coords o u x y, twiceGram_coords,
      sqDist_coords u o, sqDist_coords v o, sqDist_coords x y]
  exact scalar_identity _ _ _ _ _ _

/-- The discriminant is four times the squared oriented area of the two anchor vectors. -/
theorem discriminant_area (o u v : Plane) :
    4*sqDist u o*sqDist v o-(twiceGram o u v)^2 =
      4*((u 0-o 0)*(v 1-o 1)-(u 1-o 1)*(v 0-o 0))^2 := by
  rw [twiceGram_coords, sqDist_coords, sqDist_coords]
  ring

/-- The common scale may be any positive real. Only the scaled anchor data
and the two differences of squared distances at each site must be rational. -/
theorem diagonal_model (A : Finset Plane) (o u v : Plane) (L : ℝ) (a b c : ℚ)
    (mark : Plane → ℚ × ℚ) (positive : 0 < L)
    (ea : L*(a : ℝ) = sqDist u o) (eb : L*(b : ℝ) = sqDist v o)
    (ec : L*(c : ℝ) = sqDist u v)
    (marks : ∀ p ∈ A, L*((mark p).1 : ℝ) = sqDist p o - sqDist p u ∧
      L*((mark p).2 : ℝ) = sqDist p o - sqDist p v)
    (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
    (((coordinates a b c mark x).1 : ℝ)-((coordinates a b c mark y).1 : ℝ))^2 +
        (discriminant a b c : ℝ) *
          (((coordinates a b c mark x).2 : ℝ)-((coordinates a b c mark y).2 : ℝ))^2 =
      (4*(a : ℝ)*(discriminant a b c : ℝ)/L)*(dist x y)^2 := by
  let X := ((mark x).1 : ℝ) - ((mark y).1 : ℝ)
  let Y := ((mark x).2 : ℝ) - ((mark y).2 : ℝ)
  let H := (a : ℝ)+(b : ℝ)-(c : ℝ)
  let D := 4*(a : ℝ)*(b : ℝ)-H^2
  obtain ⟨xu,xv⟩ := marks x hx
  obtain ⟨yu,yv⟩ := marks y hy
  have gx : gap o u x y = L*X := by
    dsimp [gap,X]
    linear_combination -xu+yu
  have gy : gap o v x y = L*Y := by
    dsimp [gap,Y]
    linear_combination -xv+yv
  have gh : twiceGram o u v = L*H := by
    dsimp [twiceGram,H]
    linear_combination -ea-eb+ec
  have raw := raw_identity o u v x y
  rw [gx,gy,gh,←ea,←eb] at raw
  change _ = _ * (dist x y)^2 at raw
  have simplified : L*((2*(a : ℝ)*Y-H*X)^2+D*X^2) =
      4*(a : ℝ)*D*(dist x y)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 positive.ne')
    dsimp only [D]
    linear_combination raw
  have front : ((coordinates a b c mark x).1 : ℝ) - ((coordinates a b c mark y).1 : ℝ) =
      2*(a : ℝ)*Y-H*X := by
    dsimp [coordinates, X, Y, H]
    push_cast
    ring
  have coeff : (discriminant a b c : ℝ) = D := by
    dsimp [discriminant,D,H]
    push_cast
    ring
  rw [front,coeff]
  change (2*(a : ℝ)*Y-H*X)^2+D*X^2 = (4*(a : ℝ)*D/L)*(dist x y)^2
  calc
    _ = (4*(a : ℝ)*D*(dist x y)^2)/L := (eq_div_iff positive.ne').2 (by linear_combination simplified)
    _ = _ := by ring

/-- A scaled rational squared-distance table supplies the rational orthogonal marks
without needing any rational Cartesian coordinates for the original sites. -/
theorem table_model (A : Finset Plane) (o u v : Plane) (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (L : ℝ) (positive : 0 < L) (q : Plane → Plane → ℚ)
    (table : ∀ x ∈ A, ∀ y ∈ A, L*(q x y : ℝ) = sqDist x y) :
    ∃ site : Plane → ℚ × ℚ, ∀ x ∈ A, ∀ y ∈ A,
      (((site x).1 : ℝ)-((site y).1 : ℝ))^2 +
        (discriminant (q u o) (q v o) (q u v) : ℝ)*(((site x).2 : ℝ)-((site y).2 : ℝ))^2 =
        (4*(q u o : ℝ)*(discriminant (q u o) (q v o) (q u v) : ℝ)/L)*(dist x y)^2 := by
  let marks (p : Plane) := (q p o - q p u, q p o - q p v)
  refine ⟨coordinates (q u o) (q v o) (q u v) marks, ?_⟩
  apply diagonal_model A o u v L (q u o) (q v o) (q u v) marks positive
    (table u hu o ho) (table v hv o ho) (table u hu v hv)
  intro p hp
  dsimp [marks]
  push_cast
  constructor
  · linear_combination table p hp o ho - table p hp u hu
  · linear_combination table p hp o ho - table p hp v hv

end Erdos132.IntrinsicGramAnchors

#print axioms Erdos132.IntrinsicGramAnchors.raw_identity
#print axioms Erdos132.IntrinsicGramAnchors.discriminant_area
#print axioms Erdos132.IntrinsicGramAnchors.diagonal_model
#print axioms Erdos132.IntrinsicGramAnchors.table_model
