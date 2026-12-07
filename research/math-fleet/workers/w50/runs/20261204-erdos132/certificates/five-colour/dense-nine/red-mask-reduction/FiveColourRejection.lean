module
public import AmalgamationBatch
public section
namespace Erdos132.FiveColourRejection
open Erdos132.Coverage Erdos132.Coverage.Catalogue

structure Entry where
  /-- The ambient order is one more than old. -/
  old : Nat
  word : Nat
  /-- IDs from the catalogue designate algebraic obstructions. 5525
  designates two distinct circle centres with three common sites. -/
  source : Nat
  vertices : Nat
  palette : Nat
  deriving Inhabited

@[expose] def board (n w : Nat) (i j : Fin n) : Fin 5 :=
  ⟨(w / 5^(edgePos n i.val j.val))%5,Nat.mod_lt _ (by decide)⟩

@[expose] def token (e : Entry) (i : Nat) : Fin (e.old+1) :=
  ⟨((e.vertices/16^i)%16)%(e.old+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

@[expose] def hue (e : Entry) (c : Fin 4) : Fin 5 :=
  ⟨((e.palette/8^c.val)%8)%5,Nat.mod_lt _ (by decide)⟩

@[expose] def edge (e : Entry) (a b : Fin (e.old+1)) : Fin 5 :=
  board (e.old+1) e.word (lower a b) (upper a b)

@[expose] def Four (e : Entry) (id : Id) : Prop :=
  (∀ i j : Fin (sites id),token e i.val=token e j.val → i=j) ∧
  (∀ i j : Fin 4,hue e i=hue e j → i=j) ∧
  (∀ i j : Fin (sites id), i≠j →
   edge e (token e i.val) (token e j.val)=hue e (packed (sites id) (codes id) (lower i j) (upper i j)))

@[expose] def Circle (e : Entry) : Prop :=
  (∀ i j : Fin 5,token e i.val=token e j.val → i=j) ∧
    edge e (token e 0) (token e 2)=edge e (token e 0) (token e 3) ∧
    edge e (token e 0) (token e 2)=edge e (token e 0) (token e 4) ∧
    edge e (token e 1) (token e 2)=edge e (token e 1) (token e 3) ∧
    edge e (token e 1) (token e 2)=edge e (token e 1) (token e 4)

instance four_dec (e : Entry) (i : Id) : Decidable (Four e i) := by unfold Four; infer_instance
instance circle_dec (e : Entry) : Decidable (Circle e) := by unfold Circle; infer_instance

@[expose] def test (e : Entry) : Bool :=
  if h : e.source<5525 then
    let j : Id := ⟨e.source,h⟩
    Erdos132.Amalgamation.forbidden j && decide (Four e j)
  else decide (e.source=5525) && decide (Circle e)

theorem alternatives (e : Entry) (h : test e=true) :
    Circle e ∨ ∃ j : Id,Erdos132.Amalgamation.forbidden j=true ∧ Four e j := by
  unfold test at h
  split at h
  · obtain ⟨marked,valid⟩ := Bool.and_eq_true_iff.mp h
    exact Or.inr ⟨_,marked,of_decide_eq_true valid⟩
  · exact Or.inl (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
end Erdos132.FiveColourRejection
#print axioms Erdos132.FiveColourRejection.alternatives
