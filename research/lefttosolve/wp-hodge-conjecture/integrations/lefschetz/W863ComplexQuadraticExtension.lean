prelude
import W863ComplexQuadraticLift

namespace W863ComplexQuadraticExtension

open W863ComplexQuadraticLift

universe u

/-- The same line after a faithful scalar extension. Here the quantifier on a
ranges over every ambient scalar, including scalars outside the coordinate field. -/
def ambientGraph {C : Type u} (embed : Scalar → C) (times : C → C → C)
    (p : C × C) : Prop := p.2 = times (embed sqrtTwo) p.1

theorem ambient_line {C : Type u} (embed : Scalar → C)
    (faithful : ∀ {z w}, embed z = embed w → z = w) (plus times : C → C → C) (bar : C → C)
    (map_mul : ∀ z w, embed (complexMul z w) = times (embed z) (embed w))
    (distrib : ∀ a x y, times a (plus x y) = plus (times a x) (times a y))
    (assoc : ∀ a b c, times (times a b) c = times a (times b c))
    (comm : ∀ a b, times a b = times b a)
    (involutive : ∀ z, bar (bar z) = z)
    (bar_mul : ∀ x y, bar (times x y) = times (bar x) (bar y))
    (bar_embed : ∀ z, bar (embed z) = embed (conjugate z)) :
    (∀ p q : C × C, ambientGraph embed times p → ambientGraph embed times q →
      ambientGraph embed times (plus p.1 q.1, plus p.2 q.2)) ∧
    (∀ a : C, ∀ p : C × C, ambientGraph embed times p →
      ambientGraph embed times (times a p.1, times a p.2)) ∧
    (∀ p : C × C, ambientGraph embed times (bar p.1, bar p.2) ↔ ambientGraph embed times p) ∧
    (∀ z : C, ∃ p : C × C, ambientGraph embed times p ∧ p.1 = z) ∧
    ¬ ∃ p : Rat × Rat, p.1 = 1 ∧ ambientGraph embed times (embed (rational p.1), embed (rational p.2)) := by
  refine ⟨?_, ?_, ?_, fun z => ⟨(z, times (embed sqrtTwo) z), rfl, rfl⟩, ?_⟩
  · intro p q hp hq
    change plus p.2 q.2 = times (embed sqrtTwo) (plus p.1 q.1)
    rw [distrib, show p.2 = _ from hp, show q.2 = _ from hq]
  · intro a p hp
    change times a p.2 = times (embed sqrtTwo) (times a p.1)
    rw [show p.2 = _ from hp, ← assoc, comm a (embed sqrtTwo), assoc]
  · intro p
    have real_root : bar (embed sqrtTwo) = embed sqrtTwo :=
      (bar_embed sqrtTwo).trans (congrArg embed (conjugate_real _))
    have commute : bar (times (embed sqrtTwo) p.1) = times (embed sqrtTwo) (bar p.1) := by
      rw [bar_mul, real_root]
    change bar p.2 = times (embed sqrtTwo) (bar p.1) ↔ p.2 = times (embed sqrtTwo) p.1
    rw [← commute]
    constructor
    · intro h
      simpa only [involutive] using congrArg bar h
    · exact congrArg bar
  · rintro ⟨p, hp, h⟩
    have r : rational p.2 = complexMul sqrtTwo (rational p.1) := faithful
      ((show embed (rational p.2) = times (embed sqrtTwo) (embed (rational p.1)) from h).trans
        (map_mul _ _).symm)
    exact one_has_no_rational_lift ⟨p, hp, r.trans (mul_sqrtTwo _)⟩

end W863ComplexQuadraticExtension
