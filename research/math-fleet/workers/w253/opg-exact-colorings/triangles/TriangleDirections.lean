prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erickson.TriangleDirections

private theorem fin_ext {L : Nat} {x y : Fin L} (hv : x.val=y.val) : x=y := by
  cases x; cases y; cases hv; rfl

/-- Subtract one residue using its representative between zero and L−1. -/
def back {L : Nat} (x h : Fin L) : Fin L :=
  ⟨if h.val ≤ x.val then x.val-h.val else L+x.val-h.val, by
    have := x.isLt
    have := h.isLt
    split <;> omega⟩

theorem back_left {L : Nat} (h x y : Fin L) (e : back x h=back y h) : x=y := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hx := x.isLt
  have hy := y.isLt
  have hh := h.isLt
  simp only [back] at he
  split at he <;> split at he <;> omega

theorem back_right {L : Nat} (x h g : Fin L) (e : back x h=back x g) : h=g := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hx := x.isLt
  have hh := h.isLt
  have hg := g.isLt
  simp only [back] at he
  split at he <;> split at he <;> omega

def twice {L : Nat} (h : Fin L) : Fin L :=
  ⟨if 2*h.val < L then 2*h.val else 2*h.val-L, by
    have := h.isLt
    split <;> omega⟩

theorem twice_inj {L : Nat} (odd : L%2=1) (h g : Fin L)
    (e : twice h=twice g) : h=g := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hh := h.isLt
  have hg := g.isLt
  simp only [twice] at he
  split at he <;> split at he <;> omega

theorem back_twice {L : Nat} (x h : Fin L) : back (back x h) h=back x (twice h) := by
  apply fin_ext
  have hx := x.isLt
  have hh := h.isLt
  simp only [back,twice]
  by_cases a : h.val ≤ x.val <;> by_cases b : 2*h.val < L <;>
    simp only [a,b,↓reduceIte] <;> (first | rfl | (split <;> split <;> omega))

/-- Three cyclic layers and e isolated vertices. -/
abbrev Side (L e : Nat) := Sum (Sum (Fin L) (Sum (Fin L) (Fin L))) (Fin e)

/-- In direction h the three vertices with the same cyclic label form a triangle. -/
def label {L e : Nat} (h : Fin L) : Side L e → Sum (Fin L) (Fin e)
  | .inl (.inl x) => .inl x
  | .inl (.inr (.inl x)) => .inl (back x h)
  | .inl (.inr (.inr x)) => .inl (back (back x h) h)
  | .inr x => .inr x

private theorem first_second {L : Nat} (x y h g : Fin L)
    (a : x=back y h) (b : x=back y g) : h=g := back_right y h g (a.symm.trans b)

private theorem first_third {L : Nat} (odd : L%2=1) (x y h g : Fin L)
    (a : x=back (back y h) h) (b : x=back (back y g) g) : h=g := by
  rw [back_twice] at a b
  exact twice_inj odd h g (back_right y _ _ (a.symm.trans b))

private theorem second_third {L : Nat} (x y h g : Fin L)
    (a : back x h=back (back y h) h) (b : back x g=back (back y g) g) : h=g :=
  first_second x y h g (back_left h _ _ a) (back_left g _ _ b)

/-- Distinct vertices share a triangle in at most one direction. -/
theorem unique_direction {L e : Nat} (odd : L%2=1) (u v : Side L e) (uv : u≠v)
    (h g : Fin L) (a : label h u=label h v) (b : label g u=label g v) : h=g := by
  rcases u with ((x|(x|x))|x) <;> rcases v with ((y|(y|y))|y) <;>
    simp only [ne_eq,label,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at a b uv
  all_goals first
    | exact False.elim a
    | exact False.elim (uv a)
    | exact False.elim (uv (back_left h _ _ a))
    | exact False.elim (uv (back_left h _ _ (back_left h _ _ a)))
    | exact first_second _ _ _ _ a b
    | exact first_second _ _ _ _ a.symm b.symm
    | exact first_third odd _ _ _ _ a b
    | exact first_third odd _ _ _ _ a.symm b.symm
    | exact second_third _ _ _ _ a b
    | exact second_third _ _ _ _ a.symm b.symm

#print axioms unique_direction
end Erickson.TriangleDirections
