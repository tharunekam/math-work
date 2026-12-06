import Mathlib

namespace MathFleet.W104.QuadraticTraceCollision

/-- A free orbit of two commuting involutions has four distinct elements. -/
theorem free_orbit {α : Type*} [Fintype α]
    (c f : α → α) (hc : Function.Involutive c)
    (hf : Function.Involutive f) (hcomm : Function.Commute c f)
    (x : α) (hcx : c x ≠ x) (hfx : f x ≠ x)
    (hfc : f x ≠ c x) : 4 ≤ Fintype.card α := by
  classical
  have hcf0 : c (f x) ≠ x := by
    intro h
    apply hfc
    calc
      f x = c (c (f x)) := (hc (f x)).symm
      _ = c x := congrArg c h
  have hcf1 : c (f x) ≠ c x := fun h => hfx (hc.injective h)
  have hcf2 : c (f x) ≠ f x := by
    intro h
    apply hcx
    calc
      c x = c (f (f x)) := congrArg c (hf x).symm
      _ = f (c (f x)) := hcomm (f x)
      _ = f (f x) := congrArg f h
      _ = x := hf x
  let s : Finset α := {c (f x), f x, c x, x}
  have hs : s.card = 4 := by
    simp [s, Finset.card_insert_of_notMem, hcf0, hcf1, hcf2, hfx, hfc, hcx]
  have h := Finset.card_le_univ s
  omega

/-- The abstract cardinality consequence for a two-pair derivative fibre. -/
theorem two_pair_orbit {α : Type*} [Fintype α]
    (c f : α → α) (hc : Function.Involutive c)
    (hf : Function.Involutive f) (hcomm : Function.Commute c f)
    (hcard : Fintype.card α ≤ 2) (x : α) (hcx : c x ≠ x) :
    f x = x ∨ f x = c x := by
  by_cases hfx : f x = x
  · exact Or.inl hfx
  by_cases hfc : f x = c x
  · exact Or.inr hfc
  have h := free_orbit c f hc hf hcomm x hcx hfx hfc
  omega

/-- Closed arithmetic: the remaining literal at degree 190 fails the rotated ambient test. -/
theorem degree190_rotated_exclusion :
    (30327152671 : ℕ) * 3011347479614249131 >
      3 * ((2^95 - 1) / 30327152671) * 13154935299 := by decide

theorem degree190_torus_product :
    (13154935299 : ℕ) * 3011347479614249131 = 2^95+1 := by decide

end MathFleet.W104.QuadraticTraceCollision

#print axioms MathFleet.W104.QuadraticTraceCollision.free_orbit
#print axioms MathFleet.W104.QuadraticTraceCollision.two_pair_orbit
#print axioms MathFleet.W104.QuadraticTraceCollision.degree190_rotated_exclusion
#print axioms MathFleet.W104.QuadraticTraceCollision.degree190_torus_product
