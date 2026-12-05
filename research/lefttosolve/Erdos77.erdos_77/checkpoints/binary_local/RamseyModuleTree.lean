import RamseyModuleMixed
import RamseyTwinTree
import Mathlib.Data.Fintype.BigOperators

namespace Erdos77Modules

open Erdos77AdaptiveTwins

instance treeFintype : (t : Tree) → Fintype (Vertex t)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node _ a b => by
    letI := treeFintype a
    letI := treeFintype b
    exact inferInstanceAs (Fintype (Vertex a⊕Vertex b))

private theorem symmetric_edge (t : Tree) (x y : Vertex t) : edge t x y=edge t y x:=by
  induction t with
  | leaf => rfl
  | node d a b ia ib =>
    cases x with
    | inl x =>
      cases y with
      | inl y => exact ia x y
      | inr y => rfl
    | inr x =>
      cases y with
      | inl y => rfl
      | inr y => exact ib x y

def treeGraph (t : Tree) : SimpleGraph (Vertex t) where
  Adj x y:=x≠y∧edge t x y=true
  symm:=⟨fun x y h=>⟨h.1.symm,(symmetric_edge t y x).trans h.2⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩

private theorem native_count (t : Tree) (s : Vertex t→Bool) :
    count t s=∑x : Vertex t,if s x then 1 else 0:=by
  induction t with
  | leaf =>
    change (if s () then 1 else 0) = ∑x : Unit,if s x then 1 else 0
    exact (Fintype.sum_unique (fun x : Unit=>if s x then (1:ℕ) else 0)).symm
  | node d a b ia ib =>
    change count a (fun x=>s (.inl x))+count b (fun y=>s (.inr y)) =
      ∑z : Vertex a ⊕ Vertex b,if s z then 1 else 0
    rw [Fintype.sum_sum_type,ia,ib]

private theorem budget_le_num (t : Tree) (c : Bool) :
    budget c t≤(if c then treeGraph t else (treeGraph t)ᶜ).cliqueNum:=by
  classical
  obtain ⟨s,mono,sz⟩:=budget_attained t c
  let S:=Finset.univ.filter (fun x : Vertex t=>s x=true)
  have cl : (if c then treeGraph t else (treeGraph t)ᶜ).IsClique S:=by
    intro x hx y hy ne
    have col:=mono x y ne (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    cases c with
    | true => exact ⟨ne,col⟩
    | false =>
      exact ⟨ne,fun h=>by have impossible:=col.symm.trans h.2;contradiction⟩
  have card : count t s=S.card:=by
    rw [native_count]
    simp only [S,Finset.sum_boole,Nat.cast_id]
  rw [←sz,card]
  exact cl.card_le_cliqueNum

theorem tree_order_le_native_product (t : Tree) :
    Fintype.card (Vertex t)≤(treeGraph t).cliqueNum*(treeGraph t)ᶜ.cliqueNum:=by
  have n : ∀a : Tree,Fintype.card (Vertex a)=leaves a:=by
    intro a
    induction a with
    | leaf =>
      change Fintype.card Unit=1
      exact Fintype.card_unique
    | node d a b ia ib =>
      change Fintype.card (Vertex a ⊕ Vertex b)=leaves a+leaves b
      rw [Fintype.card_sum,ia,ib]
  rw [n]
  exact (leaves_le_product t).trans (Nat.mul_le_mul (budget_le_num t true) (budget_le_num t false))

private theorem empty_of_small {W : Type*} [Finite W] (H : SimpleGraph W) (small : H.cliqueNum≤1) :
    H=⊥:=by
  apply H.cliqueFree_two.mp
  intro S hit
  have le:=hit.isClique.card_le_cliqueNum
  rw [hit.card_eq] at le
  omega

/-- An actual adaptive twin tree placed as a homogeneous fiber of any extremal
two-coloring must have all its edges red or all its edges blue. -/
theorem critical_twin_tree_pure {V : Type*} [Fintype V] (G : SimpleGraph V) (t : Tree)
    (touch : V→Prop) {k l : ℕ}
    (critical : SimpleGraph.classicalRamsey k l≤Fintype.card V+Fintype.card (Vertex t)+1)
    (red : (attach G (treeGraph t) touch).CliqueFree k)
    (blue : (attach G (treeGraph t) touch)ᶜ.CliqueFree l) :
    treeGraph t=⊥ ∨ treeGraph t=⊤:=by
  rcases product_bounded_module_pure G (treeGraph t) touch critical red blue
      (tree_order_le_native_product t) with r|b
  · exact Or.inl (empty_of_small _ r)
  · have e:=congrArg (fun H : SimpleGraph (Vertex t)=>Hᶜ) (empty_of_small _ b)
    exact Or.inr (by simpa only [compl_compl,compl_bot] using e)

end Erdos77Modules

#print axioms Erdos77Modules.tree_order_le_native_product
#print axioms Erdos77Modules.critical_twin_tree_pure
