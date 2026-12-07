module
prelude
public import Init.ByCases
public import Init.RCases
public import Init.Classical

@[expose] public section
namespace Erdos41.MomentFlagEscape

/-- If the multiplier is outside a subfield, a nonzero old value times
that multiplier cannot be old. Only division closure and cancellation
are used, so this also applies in a division ring with right division. -/
theorem outside {K : Type} (zero : K) (mul div : K → K → K)
    (cancel : ∀ a b, b≠zero → div (mul a b) b=a)
    (old : K → Prop) (closed : ∀ a b, old a → old b → old (div a b))
    {x v : K} (new : ¬old x) (hv : old v) (nz : v≠zero) :
    ¬ old (mul x v) := by
  intro h
  have recover := closed (mul x v) v h hv
  rw [cancel x v nz] at recover
  exact new recover

/-- Cancellation of two elements of U+xV, for U,V in the old field.
The hypotheses below are elementary operation laws; they do not
presuppose independence, dimensions, or a growth estimate. -/
theorem split_injective {K : Type} (zero : K) (add sub mul div : K → K → K)
    (cancel : ∀ a b, b≠zero → div (mul a b) b=a)
    (distrib : ∀ a b c, mul a (sub b c)=sub (mul a b) (mul a c))
    (subtract : ∀ a b c d, add a b=add c d → sub b d=sub c a)
    (subzero : ∀ a b, sub a b=zero → a=b)
    (addcancel : ∀ a c b, add a b=add c b → a=c)
    (old : K → Prop) (divclosed : ∀ a b, old a → old b → old (div a b))
    (subclosed : ∀ a b, old a → old b → old (sub a b))
    {x a b c d : K} (new : ¬old x)
    (ha : old a) (hb : old b) (hc : old c) (hd : old d)
    (eq : add a (mul x b)=add c (mul x d)) : a=c ∧ b=d := by
  rcases Classical.em (b=d) with same|same
  · subst d
    exact ⟨addcancel a c (mul x b) eq, rfl⟩
  · have nz : sub b d≠zero := fun h => same (subzero b d h)
    have denied := outside zero mul div cancel old divclosed new (subclosed b d hb hd) nz
    have diff := subtract a (mul x b) c (mul x d) eq
    have h : old (mul x (sub b d)) := by
      rw [distrib, diff]
      exact subclosed c a hc ha
    exact False.elim (denied h)

end Erdos41.MomentFlagEscape
