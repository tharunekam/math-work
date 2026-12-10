import Mathlib

/-! Relation-level line-at-infinity extension. The degree correction and
finite-field construction are separate mathematical obligations. -/

namespace Erdos552.InfinityFiber

variable {V W : Type*}

/-- Add an independent set of new vertices, with arbitrary old/new incidence. -/
def extendAdj (A : V → V → Prop) (I : V → W → Prop) :
    Sum V W → Sum V W → Prop
  | .inl u, .inl v => A u v
  | .inl u, .inr w => I u w
  | .inr w, .inl u => I u w
  | .inr _, .inr _ => False

theorem extend_symm (A : V → V → Prop) (I : V → W → Prop)
    (hA : ∀ u v, A u v → A v u) :
    ∀ u v, extendAdj A I u v → extendAdj A I v u := by
  intro u v h
  cases u <;> cases v <;> simp only [extendAdj] at *
  · exact hA _ _ h
  · exact h
  · exact h
  · exact h

theorem extend_loopless (A : V → V → Prop) (I : V → W → Prop)
    (hA : ∀ u, ¬ A u u) : ∀ u, ¬ extendAdj A I u u := by
  intro u
  cases u with
  | inl u => exact hA u
  | inr w => simp [extendAdj]

/-- If old-old common neighbors are unique, points of one fiber share no
old neighbor, each point meets a given fiber at most once, and each new
vertex is incident only to its own fiber, common neighbors remain unique. -/
theorem extend_common_unique
    (A : V → V → Prop) (I : V → W → Prop) (f : V → W)
    (hhost : ∀ u v x y : V, A u x → A v x → A u y → A v y → u = v ∨ x = y)
    (hsame : ∀ u v x : V, A u x → A v x → f u = f v → u = v)
    (hone : ∀ u x y : V, A u x → A u y → f x = f y → x = y)
    (hI : ∀ v w, I v w → f v = w) :
    ∀ u v x y : Sum V W,
      extendAdj A I u x → extendAdj A I v x →
      extendAdj A I u y → extendAdj A I v y → u = v ∨ x = y := by
  intro u v x y hux hvx huy hvy
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          rcases hhost u v x y hux hvx huy hvy with h | h
          · exact Or.inl (congrArg Sum.inl h)
          · exact Or.inr (congrArg Sum.inl h)
        | inr y =>
          exact Or.inl (congrArg Sum.inl
            (hsame u v x hux hvx ((hI u y huy).trans (hI v y hvy).symm)))
      | inr x =>
        cases y with
        | inl y =>
          exact Or.inl (congrArg Sum.inl
            (hsame u v y huy hvy ((hI u x hux).trans (hI v x hvx).symm)))
        | inr y =>
          exact Or.inr (congrArg Sum.inr ((hI u x hux).symm.trans (hI u y huy)))
    | inr v =>
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          exact Or.inr (congrArg Sum.inl
            (hone u x y hux huy ((hI x v hvx).trans (hI y v hvy).symm)))
        | inr y => exact False.elim hvy
      | inr x => exact False.elim hvx
  | inr u =>
    cases v with
    | inl v =>
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          exact Or.inr (congrArg Sum.inl
            (hone v x y hvx hvy ((hI x u hux).trans (hI y u huy).symm)))
        | inr y => exact False.elim huy
      | inr x => exact False.elim hux
    | inr v =>
      cases x with
      | inl x =>
        exact Or.inl (congrArg Sum.inr ((hI x u hux).symm.trans (hI x v hvx)))
      | inr x => exact False.elim hux

end Erdos552.InfinityFiber

#print axioms Erdos552.InfinityFiber.extend_symm
#print axioms Erdos552.InfinityFiber.extend_loopless
#print axioms Erdos552.InfinityFiber.extend_common_unique
