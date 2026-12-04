/- SPDX-License-Identifier: Apache-2.0
Iterated free ultrafilters on a well-founded leaf tree. A compatible pool of
types gives an independent set of all its represented principal leaves.
-/
import W19StableUltrafilter
import W19PrefixTree
namespace W19StableTreeFilters
open Filter Set W19PrefixTree W19StableUltrafilter
universe u
noncomputable section
variable {V : Type u}

abbrev Node (V : Type u) := (t : Tree) × (Leaf t → V)
def tip (v : V) : Node V := ⟨.leaf,fun _=>v⟩
def branch : Node V → Prop
  | ⟨.node _,_⟩ => True
  | _ => False

def child : Node V → ℕ → Node V
  | ⟨.node c,j⟩,i => ⟨c i,fun x=>j (toLex ⟨i,x⟩)⟩
  | p,_ => p

def label (base : V) : (t : Tree) → (Leaf t→V) → Ultrafilter V
  | .empty,_ => pure base
  | .leaf,j => pure (j PUnit.unit)
  | .node c,j => (Filter.hyperfilter ℕ).bind (fun i => label base (c i) (fun x=>j (toLex ⟨i,x⟩)))

def Compatible (G : SimpleGraph V) (base : V) (p q : Node V) : Prop :=
  ¬Lift G (label base p.1 p.2) (label base q.1 q.2)

theorem localChoice (G : SimpleGraph V) (base : V) (p : Node V) (hp : branch p) (F : Finset (Node V))
    (past : ∀ q∈F,Compatible G base p q) (m : ℕ) :
    ∃ n>m,∀ q∈F,Compatible G base (child p n) q := by
  rcases p with ⟨t,j⟩
  cases t with
  | empty => exact hp.elim
  | leaf => exact hp.elim
  | node c =>
    exact fresh_child G (Filter.hyperfilter ℕ)
      (fun i=>label base (c i) (fun x=>j (toLex ⟨i,x⟩))) F (fun q=>label base q.1 q.2)
      past Nat.hyperfilter_le_atTop m

theorem compatible_refl (G : SimpleGraph V) (base : V) (free : G.CliqueFree 3) (p : Node V) :
    Compatible G base p p := no_diagonal G free _

theorem compatible_symm (G : SimpleGraph V) (base : V) (no : ¬Half G) (p q : Node V)
    (h : Compatible G base p q) : Compatible G base q p :=
  fun other=>h ((commutes G no _ _).mpr other)

def leaves (P : Set (Node V)) : Set V := {v | tip v∈P}

theorem independent (G : SimpleGraph V) (base : V) (P : Set (Node V))
    (all : ∀ p∈P,∀ q∈P,Compatible G base p q) : G.IsIndepSet (leaves P) := by
  intro x hx y hy _ edge
  exact all (tip x) hx (tip y) hy ((pure_pure G x y).mpr edge)
end
end W19StableTreeFilters
