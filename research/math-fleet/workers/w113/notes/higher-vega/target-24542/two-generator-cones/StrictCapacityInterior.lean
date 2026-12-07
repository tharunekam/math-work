import CapacityQuadratics

open Std Lean.Grind
namespace W113.CapacityQuadratics

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Strict positivity at every positive binary mixture. The two axes may have zero cost slack. -/
def PositiveInterior2 (a b c : R) : Prop :=
  ∀ x y : R, 0 < x → 0 < y → 0 < q2 a b c x y

def InteriorTest2 (a b c : R) : Prop :=
  0 < b ∨ (b = 0 ∧ (0 < a ∨ 0 < c)) ∨ (b < 0 ∧ b^2 < a*c)

theorem interior_test_suffices {a b c : R} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (accepted : InteriorTest2 a b c) : PositiveInterior2 a b c := by
  intro x y hx hy
  have xs := OrderedRing.sq_pos (a := x) (by grind)
  have ys := OrderedRing.sq_pos (a := y) (by grind)
  have ax := OrderedRing.mul_nonneg ha (OrderedRing.sq_nonneg (a := x))
  have cy := OrderedRing.mul_nonneg hc (OrderedRing.sq_nonneg (a := y))
  rcases accepted with h | ⟨hb,hpos⟩ | ⟨hb,hd⟩
  · have m := OrderedRing.mul_pos (OrderedRing.mul_pos h hx) hy
    unfold q2
    grind
  · subst b
    rcases hpos with h | h
    · have m := OrderedRing.mul_pos h xs
      unfold q2
      grind
    · have m := OrderedRing.mul_pos h ys
      unfold q2
      grind
  · have hsq := OrderedRing.sq_pos (a := b) (by grind)
    have ap : 0 < a := by
      by_cases hz : a = 0
      · subst a
        grind
      · grind
    have rest := OrderedRing.mul_pos (show 0 < a*c-b^2 by grind) ys
    have square := OrderedRing.sq_nonneg (a := a*x+b*y)
    have ident := two_squares a b c x y
    have product : 0 < a * q2 a b c x y := by grind
    by_cases pos : 0 < q2 a b c x y
    · exact pos
    · have opposite := OrderedRing.mul_nonneg ha (show 0 ≤ -(q2 a b c x y) by grind)
      grind

/-- Under the independently tested weak binary condition the strict test is exact. -/
theorem interior_test_iff {a b c : R} (closed : Test2 a b c) :
    PositiveInterior2 a b c ↔ InteriorTest2 a b c := by
  obtain ⟨ha,hc,hcase⟩ := closed
  constructor
  · intro h
    by_cases hp : 0 < b
    · exact Or.inl hp
    · by_cases hzero : b = 0
      · apply Or.inr
        apply Or.inl
        refine ⟨hzero,?_⟩
        have hp1 : (0:R) < 1 := by grind
        have val := h 1 1 hp1 hp1
        unfold q2 at val
        grind
      · have hb : b < 0 := by grind
        have hd : b^2 ≤ a*c := hcase.resolve_left (by grind)
        have sq := OrderedRing.sq_pos (a := b) (by grind)
        have apos : 0 < a := by
          by_cases hz : a = 0
          · subst a
            grind
          · grind
        have val := h (-b) a (by grind) apos
        have formula : q2 a b c (-b) a = a*(a*c-b^2) := by unfold q2; grind
        have hne : b^2 ≠ a*c := by
          intro heq
          have diff : a*c-b^2 = 0 := by grind
          rw [formula, diff] at val
          grind
        exact Or.inr (Or.inr ⟨hb, by grind⟩)
  · exact interior_test_suffices ha hc

theorem strict_schur_interior {a b c d e f : R} (ha : 0 < a)
    (strict : PositiveInterior2 (a*d-b^2) (a*e-b*c) (a*f-c^2))
    (x y z : R) (hy : 0 < y) (hz : 0 < z) : 0 < q3 a b c d e f x y z := by
  have right := strict y z hy hz
  have square := OrderedRing.sq_nonneg (a := a*x+b*y+c*z)
  have identity := three_squares a b c d e f x y z
  have product : 0 < a*q3 a b c d e f x y z := by grind
  by_cases pos : 0 < q3 a b c d e f x y z
  · exact pos
  · have opposite := OrderedRing.mul_nonneg (show 0 ≤ a by grind)
        (show 0 ≤ -(q3 a b c d e f x y z) by grind)
    grind

#print axioms interior_test_iff
#print axioms strict_schur_interior
end W113.CapacityQuadratics
