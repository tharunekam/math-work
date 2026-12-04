/- SPDX-License-Identifier: Apache-2.0
Assemble the leaves of countably many trees along a monotone partition.
-/
import W19PrefixTree
import Mathlib.SetTheory.Ordinal.Principal
namespace W19PrefixAssembly
open Ordinal W19PrefixTree Set

noncomputable def fiberIso {A : Type} [LinearOrder A] [WellFoundedLT A] (q : A → ℕ)
    (f : ℕ → Tree) (h : ∀ i, typeLT (Leaf (f i)) = typeLT {x : A | q x = i}) (i : ℕ) :
    Leaf (f i) ≃o {x : A | q x=i} :=
  OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp (h i)))

theorem assemble {A : Type} [LinearOrder A] [WellFoundedLT A] (q : A → ℕ) (hm : Monotone q)
    (f : ℕ → Tree) (h : ∀ i, typeLT (Leaf (f i)) = typeLT {x : A | q x = i}) :
    typeLT (Leaf (.node f)) = typeLT A := by
  classical
  let e := fiberIso q f h
  let g : Leaf (.node f) → A := fun p => (e p.1 p.2).1
  have keyg (w : Leaf (.node f)) : q (g w) = w.1 := (e w.1 w.2).2
  have strict : StrictMono g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hxy
    change Sigma.Lex (· < ·) (fun k (x y : Leaf (f k)) => x < y) ⟨i,x⟩ ⟨j,y⟩ at hxy
    cases hxy with
    | left a b hij =>
      apply lt_of_not_ge
      intro hyx
      have hq := hm hyx
      have hj : q (g ⟨j,y⟩) = j := keyg _
      have hi : q (g ⟨i,x⟩) = i := keyg _
      exact (not_le_of_gt hij) (hj ▸ hi ▸ hq)
    | right _ _ h =>
      exact (e _).strictMono h
  have onto : Function.Surjective g := by
    intro x
    let u : {z : A | q z = q x} := ⟨x,rfl⟩
    refine ⟨toLex ⟨q x,(e (q x)).symm u⟩,?_⟩
    change (e (q x) ((e (q x)).symm u)).1 = x
    rw [OrderIso.apply_symm_apply]
  exact (StrictMono.orderIsoOfRightInverse g strict (fun x => (onto x).choose) (fun x => (onto x).choose_spec)).ordinalType_congr

end W19PrefixAssembly
