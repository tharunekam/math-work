prelude
import Init.Data.Fin.Basic

namespace MO515077.SingularSections

theorem injective_of_fourth {A : Type} (s : A → A)
    (four : ∀ x, s (s (s (s x))) = x) : ∀ {x y : A}, s x = s y → x = y :=
  fun {x y} e => (four x).symm.trans ((congrArg (fun z => s (s (s z))) e).trans (four y))

def exterior {A : Type} (s : A → A) (P : A → Prop) [DecidablePred P] (x : A) : A :=
  if P (s x) then s (s (s x)) else s x

private theorem positive {A : Type} (s : A → A) (P : A → Prop) [DecidablePred P]
    {x : A} (h : P (s x)) : exterior s P x = s (s (s x)) := if_pos h

private theorem negative {A : Type} (s : A → A) (P : A → Prop) [DecidablePred P]
    {x : A} (h : ¬ P (s x)) : exterior s P x = s x := if_neg h

theorem exterior_outside {A : Type} (s : A → A) (P : A → Prop) [DecidablePred P]
    (anti : ∀ x, P x → ¬ P (s (s x))) (x : A) : ¬ P (exterior s P x) :=
  fun bad => if h : P (s x) then anti (s x) h (Eq.mp (congrArg P (positive s P h)) bad)
             else h (Eq.mp (congrArg P (negative s P h)) bad)

theorem exterior_injective_on {A : Type} (s : A → A) (P : A → Prop) [DecidablePred P]
    (four : ∀ x, s (s (s (s x))) = x) (anti : ∀ x, P x → ¬ P (s (s x)))
    {x y : A} (px : P x) (py : P y) (e : exterior s P x = exterior s P y) : x = y :=
  let inj : ∀ {a b : A}, s a = s b → a = b := injective_of_fourth s four
  if hx : P (s x) then
    if hy : P (s y) then
      inj (inj (inj ((positive s P hx).symm.trans (e.trans (positive s P hy)))))
    else
      let eq : s (s x) = y := inj ((positive s P hx).symm.trans (e.trans (negative s P hy)))
      False.elim (anti x px (Eq.mpr (congrArg P eq) py))
  else
    if hy : P (s y) then
      let eq : x = s (s y) := inj ((negative s P hx).symm.trans (e.trans (positive s P hy)))
      False.elim (anti y py (Eq.mp (congrArg P eq) px))
    else
      inj ((negative s P hx).symm.trans (e.trans (negative s P hy)))

#print axioms injective_of_fourth
#print axioms exterior_outside
#print axioms exterior_injective_on

end MO515077.SingularSections
