import Mathlib

namespace Erdos19Packing

/-- Assigning the single hole x the old color of y, then leaving y uncovered,
preserves properness when y was the only member of that color blocking x. -/
theorem swap_single_hole {E I : Type*} [DecidableEq E]
    (compatible : E → E → Prop) (sym : ∀ a b, compatible a b → compatible b a)
    (c : E → I) (x y : E) (_xy : x ≠ y)
    (proper : ∀ a b, a ≠ x → b ≠ x → a ≠ b → c a = c b → compatible a b)
    (uniqueBlocker : ∀ a, a ≠ x → a ≠ y → c a = c y → compatible x a) :
    let d := fun a => if a = x then c y else c a
    ∀ a b, a ≠ y → b ≠ y → a ≠ b → d a = d b → compatible a b := by
  intro d a b ay by' ne eqn
  by_cases ax : a = x
  · subst a
    have bx : b ≠ x := ne.symm
    exact uniqueBlocker b bx by' (by simpa [d, bx] using eqn.symm)
  by_cases bx : b = x
  · subst b
    exact sym x a (uniqueBlocker a ax ay (by simpa [d, ax] using eqn))
  exact proper a b ax bx ne (by simpa [d, ax, bx] using eqn)

/-- Once an untouched class j is available to the new hole y, the same
palette colors the whole family. -/
theorem finish_single_hole_swap {E I : Type*} [DecidableEq E]
    (compatible : E → E → Prop) (sym : ∀ a b, compatible a b → compatible b a)
    (c : E → I) (x y : E) (xy : x ≠ y) (j : I) (different : j ≠ c y)
    (proper : ∀ a b, a ≠ x → b ≠ x → a ≠ b → c a = c b → compatible a b)
    (uniqueBlocker : ∀ a, a ≠ x → a ≠ y → c a = c y → compatible x a)
    (absorb : ∀ a, a ≠ x → a ≠ y → c a = j → compatible y a) :
    ∃ d : E → I, ∀ a b, a ≠ b → d a = d b → compatible a b := by
  let d (a : E) := if a = x then c y else c a
  have safe := swap_single_hole compatible sym c x y xy proper uniqueBlocker
  have intoHole (a : E) (ay : a ≠ y) (slot : d a = j) : compatible y a := by
    by_cases ax : a = x
    · subst a
      exact (different (by simpa [d] using slot.symm)).elim
    exact absorb a ax ay (by simpa [d, ax] using slot)
  refine ⟨fun a => if a = y then j else d a, ?_⟩
  intro a b ne eqn
  by_cases ay : a = y
  · subst a
    have by' : b ≠ y := ne.symm
    exact intoHole b by' (by simpa [by'] using eqn.symm)
  by_cases by' : b = y
  · subst b
    exact sym y a (intoHole a ay (by simpa [ay] using eqn))
  exact safe a b ay by' ne (by simpa only [if_neg ay, if_neg by'] using eqn)

end Erdos19Packing
