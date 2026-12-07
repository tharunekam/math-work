import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos132.LacunaryChordEllipse

theorem projected (x y u v r c : ℝ) (hr : 0<r)
    (p : x^2+y^2=r^2) (q : u^2+v^2=r^2) (dot : x*u+y*v=c*r^2) :
    x^2+u^2-2*c*x*u=r^2*(1-c^2) := by
  have id : (x^2+y^2)*u^2+(u^2+v^2)*x^2-2*(x*u+y*v)*x*u =
      (x^2+y^2)*(u^2+v^2)-(x*u+y*v)^2 := by ring
  rw [p,q,dot] at id
  have van : r^2*(x^2+u^2-2*c*x*u-r^2*(1-c^2))=0 := by
    linear_combination id
  exact sub_eq_zero.mp ((mul_eq_zero.mp van).resolve_left (sq_pos_of_pos hr).ne')

/-- The observed squared chord supplies a single fixed bounded ellipse for the
two projected normal coordinates; the diameter case is excluded here. -/
theorem chord (x y u v r d : ℝ) (hr : 0<r)
    (p : x^2+y^2=r^2) (q : u^2+v^2=r^2)
    (sq : (x-u)^2+(y-v)^2=d) (lo : 0<d) (hi : d<4*r^2) :
    let c := 1-d/(2*r^2)
    -1<c ∧ c<1 ∧ x^2+u^2-2*c*x*u=r^2*(1-c^2) := by
  let c := 1-d/(2*r^2)
  have den : 0<2*r^2 := by positivity
  have gp := div_pos lo den
  have smaller : d/(2*r^2)<2 := (div_lt_iff₀ den).mpr (by linarith only [hi])
  have dot : x*u+y*v=c*r^2 := by
    have f : x*u+y*v=r^2-d/2 := by nlinarith only [p,q,sq]
    rw [f]
    dsimp only [c]
    field_simp [hr.ne'] <;> ring
  exact ⟨by dsimp [c]; linarith only [smaller],
    by dsimp [c]; linarith only [gp],projected x y u v r c hr p q dot⟩

/-- A factor-of-five band on either side has room for at most three consecutive
integer exponents, since a three-step increase multiplies a magnitude by 64. -/
theorem band (low high reference : ℝ) (hr : 0<reference)
    (l : reference≤5*low) (h : high≤5*reference) : ¬64*low≤high := by linarith

end Erdos132.LacunaryChordEllipse
#print axioms Erdos132.LacunaryChordEllipse.projected
#print axioms Erdos132.LacunaryChordEllipse.chord
#print axioms Erdos132.LacunaryChordEllipse.band
