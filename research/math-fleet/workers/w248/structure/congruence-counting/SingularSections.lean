import Lean

namespace MO515077.SingularSections

theorem injective_of_fourth {A : Type} (s : A → A)
    (four : ∀ x, s (s (s (s x))) = x) : Function.Injective s := by
  intro x y eq
  calc
    x = s (s (s (s x))) := (four x).symm
    _ = s (s (s (s y))) := congrArg (fun z => s (s (s z))) eq
    _ = y := four y

def exterior {A : Type} (s : A → A) (P : A → Prop) [DecidablePred P] (x : A) : A :=
  if P (s x) then s (s (s x)) else s x

theorem exterior_outside {A : Type} (s : A → A) (P : A → Prop) [DecidablePred P]
    (anti : ∀ x, P x → ¬ P (s (s x))) (x : A) : ¬ P (exterior s P x) := by
  by_cases h : P (s x)
  · simpa [exterior, h] using anti (s x) h
  · simpa [exterior, h] using h

theorem exterior_injective_on {A : Type} (s : A → A) (P : A → Prop) [DecidablePred P]
    (four : ∀ x, s (s (s (s x))) = x) (anti : ∀ x, P x → ¬ P (s (s x)))
    {x y : A} (px : P x) (py : P y) (eq : exterior s P x = exterior s P y) : x = y := by
  have inj := injective_of_fourth s four
  by_cases hx : P (s x)
  · by_cases hy : P (s y)
    · simp only [exterior, if_pos hx, if_pos hy] at eq
      exact inj (inj (inj eq))
    · simp only [exterior, if_pos hx, if_neg hy] at eq
      have e : s (s x) = y := inj eq
      exact False.elim ((anti x px) (e.symm ▸ py))
  · by_cases hy : P (s y)
    · simp only [exterior, if_neg hx, if_pos hy] at eq
      have e : x = s (s y) := inj eq
      exact False.elim ((anti y py) (e ▸ px))
    · simp only [exterior, if_neg hx, if_neg hy] at eq
      exact inj eq

#print axioms injective_of_fourth
#print axioms exterior_outside
#print axioms exterior_injective_on

end MO515077.SingularSections
