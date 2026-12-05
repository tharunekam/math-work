import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace TableauFleet

/-- Enumerate indices of the first component before those of the second. -/
def sumRanks {A B : Type*} {a b : ℕ} (u : A ≃ Fin a) (v : B ≃ Fin b) :
    (A ⊕ B) ≃ Fin (a + b) :=
  (u.sumCongr v).trans finSumFinEquiv

/-- Split the fiber of a disjoint union into the fibers of its two parts. -/
private def sumValueFiber {A B : Type*} (f : A → ℕ) (g : B → ℕ) (k : ℕ) :
    {i : A ⊕ B // Sum.elim f g i = k} ≃ ({a // f a = k} ⊕ {b // g b = k}) where
  toFun
    | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
    | ⟨.inr b, h⟩ => .inr ⟨b, h⟩
  invFun
    | .inl a => ⟨.inl a.val, a.property⟩
    | .inr b => ⟨.inr b.val, b.property⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

theorem sumValueFiber_card {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℕ) (g : B → ℕ) (k : ℕ) :
    Fintype.card {i : A ⊕ B // Sum.elim f g i = k} =
      Fintype.card {a // f a = k} + Fintype.card {b // g b = k} := by
  rw [Fintype.card_congr (sumValueFiber f g k), Fintype.card_sum]

/-- A multiplicity in the multiset of weights counts exactly one cell fiber. -/
theorem cellValueFiber_card {A : Type*} (s : Finset A) (f : A → ℕ) (k : ℕ) :
    Fintype.card {i : ↥s // f i.val = k} = (s.val.map f).count k := by
  classical
  let e : {i : ↥s // f i.val = k} ≃ ↥(s.filter (fun x => k = f x)) :=
    { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨i.val.property, i.property.symm⟩⟩
      invFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
        (Finset.mem_filter.mp x.property).2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Multiset.count_map] <;> rfl

/-- Match the j-th index of a given weight to the j-th index of that same
weight in the second enumeration. Then transport the actual entry in its
original finite alphabet. -/
noncomputable def rankedArrayEquiv {A B : Type*} [Fintype A] [Fintype B]
    {a b : ℕ} (u : A ≃ Fin a) (v : B ≃ Fin b) (f : A → ℕ) (g : B → ℕ)
    (h : ∀ k, Fintype.card {x // f x = k} = Fintype.card {y // g y = k}) :
    ((i : A) → Fin (f i)) ≃ ((j : B) → Fin (g j)) := by
  let _ : LinearOrder A := LinearOrder.lift' u u.injective
  let _ : LinearOrder B := LinearOrder.lift' v v.injective
  let matchAt (k : ℕ) : {x // f x = k} ≃ {y // g y = k} :=
    (Fintype.orderIsoFinOfCardEq {x // f x = k} rfl).symm.toEquiv.trans
      (Fintype.orderIsoFinOfCardEq {y // g y = k} (h k).symm).toEquiv
  exact Equiv.piCongr (Equiv.ofFiberEquiv matchAt) fun i =>
    finCongr (Equiv.ofFiberEquiv_map matchAt i).symm

/-- Join two arrays into a single array on their disjoint union. -/
def sumArrays {A B : Type*} (f : A → ℕ) (g : B → ℕ) :
    (((a : A) → Fin (f a)) × ((b : B) → Fin (g b))) ≃
      ((i : A ⊕ B) → Fin (Sum.elim f g i)) where
  toFun p
    | .inl a => p.1 a
    | .inr b => p.2 b
  invFun z := (fun a => z (.inl a), fun b => z (.inr b))
  left_inv _ := rfl
  right_inv z := by funext i; cases i <;> rfl

end TableauFleet
