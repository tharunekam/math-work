import Lean

namespace MO515077.TraceMatching

/-- Lift a source-dependent two-copy matching along a map of marked sets. -/
theorem lift_two_copies {X Y M : Type} (pi : X → Y)
    (up : X → M → X) (down : Y → M → Y) (tag : Y → Bool → M)
    (allowed : Y → Prop)
    (project : ∀ x k, pi (up x k) = down (pi x) k)
    (cancel : ∀ k x y, up x k = up y k → x = y)
    (separate : ∀ a b i j, allowed a → allowed b →
      down a (tag a i) = down b (tag b j) → a = b ∧ i = j)
    (x y : X) (i j : Bool) (hx : allowed (pi x)) (hy : allowed (pi y))
    (h : up x (tag (pi x) i) = up y (tag (pi y) j)) : x = y ∧ i = j := by
  have hp := congrArg pi h
  rw [project,project] at hp
  obtain ⟨hb,hi⟩ := separate (pi x) (pi y) i j hx hy hp
  rw [hb,hi] at h
  exact ⟨cancel _ _ _ h, hi⟩

/-- The three finite trace/right-column slots have at most one zero.
The arguments live in any additive system whose three displayed slots differ. -/
theorem two_outside_reserved {A : Type} (x y z blocked : A)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (x ≠ blocked ∧ y ≠ blocked) ∨ (x ≠ blocked ∧ z ≠ blocked) ∨
       (y ≠ blocked ∧ z ≠ blocked) := by
  by_cases hx : x = blocked
  · subst blocked
    exact Or.inr (Or.inr ⟨Ne.symm xy,Ne.symm xz⟩)
  by_cases hy : y = blocked
  · subst blocked
    exact Or.inr (Or.inl ⟨hx,Ne.symm yz⟩)
  exact Or.inl ⟨hx,hy⟩

/-- A digit sphere has no proper weighted progression; the difference of
the norm interpolation is exactly a positive weight times a squared gap. -/
theorem squared_digit_gap (a b x y : Int) :
    (a+b)*(a*x*x+b*y*y)-(a*x+b*y)*(a*x+b*y) = a*b*(x-y)*(x-y) := by
  grind

#print axioms lift_two_copies
#print axioms two_outside_reserved
#print axioms squared_digit_gap

end MO515077.TraceMatching
