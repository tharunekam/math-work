module

public import Mathlib.Data.Nat.Find
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace MO515077.Reachable

variable {α : Type*}

abbrev State (P : α → ℕ → Prop) := {x : α // ∃ d, P x d}

noncomputable def height (P : α → ℕ → Prop) (x : State P) : ℕ := by
  classical
  exact Nat.find x.property

theorem height_spec (P : α → ℕ → Prop) (x : State P) : P x.val (height P x) := by
  classical
  exact Nat.find_spec x.property

theorem height_le (P : α → ℕ → Prop) (x : State P) {d : ℕ} (h : P x.val d) :
    height P x ≤ d := by
  classical
  exact Nat.find_min' x.property h

theorem height_eq_iff (P : α → ℕ → Prop) (x : State P) (d : ℕ) :
    height P x = d ↔ P x.val d ∧ ∀ e < d, ¬ P x.val e := by
  classical
  exact Nat.find_eq_iff x.property

/-- Forgetting the reachability witness gives exactly the subtype used by
the registered layer. No hypothesis that every ambient element is reached
is required. -/
noncomputable def layerEquiv (P : α → ℕ → Prop) (d : ℕ) :
    {x : State P // height P x = d} ≃
      {x : α // P x d ∧ ∀ e < d, ¬ P x e} where
  toFun x := ⟨x.val.val, (height_eq_iff P x.val d).mp x.property⟩
  invFun x :=
    let r : State P := ⟨x.val, d, x.property.1⟩
    ⟨r, (height_eq_iff P r d).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_layer (P : α → ℕ → Prop) (d : ℕ) :
    Nat.card {x : α // P x d ∧ ∀ e < d, ¬ P x e} =
    Nat.card {x : State P // height P x = d} :=
  (Nat.card_congr (layerEquiv P d)).symm

/-- Across a generator edge, appending one letter in both directions
and word parity force an exact one-unit change in the minimal height. -/
theorem adjacent_height (P : α → ℕ → Prop) (x y : State P)
    (forward : ∀ d, P x.val d → P y.val (d + 1))
    (backward : ∀ d, P y.val d → P x.val (d + 1))
    (parity : ∀ a b, P y.val a → P y.val b → a % 2 = b % 2) :
    (height P y : ℤ) = (height P x : ℤ) - 1 ∨
    (height P y : ℤ) = (height P x : ℤ) + 1 := by
  have f := forward _ (height_spec P x)
  have b := backward _ (height_spec P y)
  have l := height_le P y f
  have u := height_le P x b
  have p := parity _ _ (height_spec P y) f
  omega

#print axioms layerEquiv
#print axioms card_layer
#print axioms adjacent_height

end MO515077.Reachable
