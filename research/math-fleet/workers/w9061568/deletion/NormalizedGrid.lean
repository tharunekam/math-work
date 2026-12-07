import GridCoordinates
import MelchiorAffineRow
import MelchiorIntersections
import MelchiorScaling

/-!
The middle row of a four-row patch is the line at infinity. The two
adjacent rows are the coordinate axes. Their five marked points have
abscissae (1,a₁,q,a₃,a₄) and ordinates (1,b₁,r,b₃,b₄). Three points
on the outer row, U₀, U₂, U₄, have coordinates (xᵢ,yᵢ). The hypotheses
below express only mark distinctness and incidences in this chart.
-/

namespace Erdos101.NormalizedGrid

open Lean.Grind
open MelchiorIntersections

private theorem scale_ordinate [Field K] (q r z : K) (hr : q*r = 1)
    (hq : q ≠ 0) : r*z = z/q := by
  have hd := Field.div_mul_cancel (x := z) hq
  calc
    r*z = r*((z/q)*q) := congrArg (r * ·) hd.symm
    _ = (q*r)*(z/q) := by grind
    _ = z/q := by rw [hr, Semiring.one_mul]

private theorem mark_coordinates [Field K] (x y : K) (hc : onColumn 1 1 x y)
    (ha : (x,y) ≠ (1,0)) (hb : (x,y) ≠ (0,1)) : x ≠ 0 ∧ y ≠ 0 := by
  change 1*x + 1*y = 1*1 at hc
  simp only [Semiring.one_mul] at hc
  constructor
  · intro hx
    rw [hx, Semiring.add_comm 0 y, Semiring.add_zero] at hc
    exact hb (by rw [hx, hc])
  · intro hy
    rw [hy, Semiring.add_zero] at hc
    exact ha (by rw [hc, hy])

/-- No line can contain the even marks of an outer row with these
column and diagonal incidences. No relation between the three outer
marks is assumed: two transverse intersections force their coordinates. -/
theorem outer_marks_noncollinear [Field K]
    (a₁ q a₃ a₄ b₁ r b₃ b₄ x₀ y₀ x₂ y₂ x₄ y₄ : K)
    (ha₁ : a₁ ≠ 0) (hb₃ : b₃ ≠ 0) (hends : a₄ ≠ 1)
    (hU₀A : (x₀,y₀) ≠ (1,0)) (hU₀B : (x₀,y₀) ≠ (0,1))
    (h₁f : a₁*r = b₁) (h₁b : b₁*q = a₁)
    (h₂f : q*b₃ = r*a₁) (h₂b : r*a₃ = q*b₁)
    (h₃f : a₃*b₄ = b₃*q) (h₃b : b₃*a₄ = a₃*r)
    (h₀C : onColumn 1 1 x₀ y₀)
    (h₀P : onParallel q r a₁ x₀ y₀)
    (h₂C : onColumn q r x₂ y₂)
    (h₂P₄ : onParallel a₄ b₄ a₃ x₂ y₂)
    (h₂P₀ : onParallel 1 1 a₁ x₂ y₂)
    (h₄C : onColumn a₄ b₄ x₄ y₄)
    (h₄P : onParallel q r a₃ x₄ y₄) :
    MelchiorScaling.affineDet x₀ y₀ x₂ y₂ x₄ y₄ ≠ 0 := by
  obtain ⟨hinv, ha₃, _, ha₄, hb₄⟩ :=
    GridCoordinates.five_intercept_transport a₁ q a₃ a₄ b₁ r b₃ b₄
      ha₁ hb₃ h₁f h₁b h₂f h₂b h₃f h₃b
  have hb₄sq : b₄ = r*r := by
    calc
      b₄ = (r*q)*b₄ := by rw [CommSemiring.mul_comm r q, hinv, Semiring.one_mul]
      _ = r*(q*b₄) := Semiring.mul_assoc _ _ _
      _ = r*r := congrArg (r * ·) hb₄
  have hqne : q ≠ r := by
    intro he
    exact hends (ha₄.trans ((congrArg (q * ·) he).trans hinv))
  have hsq : q^2 ≠ 1 := by
    intro he
    apply hends
    calc a₄ = q*q := ha₄
         _ = q^2 := by grind
         _ = 1 := he
  have hq0 : q ≠ 0 := by
    intro hz
    apply hends
    calc a₄ = q*q := ha₄
         _ = q*r := by rw [hz, Semiring.zero_mul, Semiring.zero_mul]
         _ = 1 := hinv
  obtain ⟨hx,hy⟩ := mark_coordinates x₀ y₀ h₀C hU₀A hU₀B
  have transverse₀₂ : 1*q - 1*r ≠ 0 := by
    intro he
    apply hqne
    grind
  have transverse₂₀ : r*1 - q*1 ≠ 0 := by
    intro he
    apply hqne
    grind
  obtain ⟨hx₂, hy₂⟩ := transport_intersection q r 1 1 q r a₁ x₀ y₀ x₂ y₂
    hinv transverse₀₂ h₀C h₀P
    (by simpa only [Semiring.mul_one] using h₂C)
    (by simpa only [ha₄, hb₄sq, ha₃] using h₂P₄)
  obtain ⟨hx₄, hy₄⟩ := transport_intersection q r q r 1 1 a₁ x₂ y₂ x₄ y₄
    hinv transverse₂₀ h₂C h₂P₀
    (by simpa only [ha₄, hb₄sq] using h₄C)
    (by simpa only [Semiring.mul_one, ha₃] using h₄P)
  have hx₄' : x₄ = q^2*x₀ := by
    calc x₄ = q*x₂ := hx₄
         _ = q*(q*x₀) := congrArg (q * ·) hx₂
         _ = q^2*x₀ := by grind
  have hy₂' : y₂ = y₀/q := hy₂.trans (scale_ordinate q r y₀ hinv hq0)
  have hy₄' : y₄ = (y₀/q)/q := by
    calc y₄ = r*y₂ := hy₄
         _ = y₂/q := scale_ordinate q r y₂ hinv hq0
         _ = (y₀/q)/q := congrArg (· / q) hy₂'
  rw [hx₂, hy₂', hx₄', hy₄']
  exact MelchiorScaling.orbit_noncollinear q x₀ y₀ hq0 hsq hx hy

/-- A proper fourth line through the three even outer marks contradicts the
normalized column and diagonal incidences. The last four hypotheses give
the line by its coefficients and its membership equations. -/
theorem proper_outer_row_impossible [Field K]
    (a₁ q a₃ a₄ b₁ r b₃ b₄ x₀ y₀ x₂ y₂ x₄ y₄ : K)
    (ha₁ : a₁ ≠ 0) (hb₃ : b₃ ≠ 0) (hends : a₄ ≠ 1)
    (hU₀A : (x₀,y₀) ≠ (1,0)) (hU₀B : (x₀,y₀) ≠ (0,1))
    (h₁f : a₁*r = b₁) (h₁b : b₁*q = a₁)
    (h₂f : q*b₃ = r*a₁) (h₂b : r*a₃ = q*b₁)
    (h₃f : a₃*b₄ = b₃*q) (h₃b : b₃*a₄ = a₃*r)
    (h₀C : onColumn 1 1 x₀ y₀)
    (h₀P : onParallel q r a₁ x₀ y₀)
    (h₂C : onColumn q r x₂ y₂)
    (h₂P₄ : onParallel a₄ b₄ a₃ x₂ y₂)
    (h₂P₀ : onParallel 1 1 a₁ x₂ y₂)
    (h₄C : onColumn a₄ b₄ x₄ y₄)
    (h₄P : onParallel q r a₃ x₄ y₄)
    (u v w : K) (hproper : u ≠ 0 ∨ v ≠ 0)
    (h₀row : u*x₀ + v*y₀ = w) (h₂row : u*x₂ + v*y₂ = w)
    (h₄row : u*x₄ + v*y₄ = w) : False :=
  outer_marks_noncollinear a₁ q a₃ a₄ b₁ r b₃ b₄ x₀ y₀ x₂ y₂ x₄ y₄
    ha₁ hb₃ hends hU₀A hU₀B h₁f h₁b h₂f h₂b h₃f h₃b
    h₀C h₀P h₂C h₂P₄ h₂P₀ h₄C h₄P
    (MelchiorAffineRow.det_zero_of_line u v w x₀ y₀ x₂ y₂ x₄ y₄
      hproper h₀row h₂row h₄row)

#print axioms outer_marks_noncollinear
#print axioms proper_outer_row_impossible

end Erdos101.NormalizedGrid
