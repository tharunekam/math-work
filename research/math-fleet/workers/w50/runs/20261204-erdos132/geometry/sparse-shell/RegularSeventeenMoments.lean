module
prelude
public import Init.Grind.Ring.Field
public import Init.Grind.Ordered.Ring
public import Init.Grind
public import Init.Classical
@[expose] public section
namespace Erdos132.RegularSeventeenMoments
open Lean.Grind

theorem eliminate {K : Type} [CommRing K] (x t : K)
    (first : 8*t+x=9)
    (second : 16*(1+t)^2+4*(1+t)*x+34*t-4*x^2=102) :
    34*((t-1)*(8*t-11))=0 := by
  have hx : x=9-8*t := by grind
  subst x
  grind

theorem missing_vertex {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (x t : K) (pinned : x^2 ≤ t) (first : 8*t+x=9)
    (second : 16*(1+t)^2+4*(1+t)*x+34*t-4*x^2=102) :
    t=1 ∧ x=1 := by
  have h := eliminate x t first second
  have c : (34:K) ≠ 0 := by grind
  cases Field.of_mul_eq_zero h with
  | inl q => exact False.elim (c q)
  | inr q =>
    cases Field.of_mul_eq_zero q with
    | inl a => grind
    | inr b =>
      have hx : x = -2 := by grind
      rw [hx] at pinned
      grind

#print axioms eliminate
#print axioms missing_vertex
end Erdos132.RegularSeventeenMoments
