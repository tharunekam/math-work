module

prelude
public import Init.Data.List.Lemmas
public import Init.Omega
import Init.RCases

@[expose] public section

set_option autoImplicit false
namespace A154258.ResidueCertificate
open Nat

structure Condition where
  modulus : Nat
  residue : Nat
deriving DecidableEq, Inhabited

def holds (n : Nat) (a : Condition) : Prop := n%a.modulus=a.residue

structure Node where
  assumptions : List Condition
  tuple : Nat
  children : List Nat
deriving Inhabited

def verifyNode (node : Nat→Node) (conflicts : Nat→List Condition) (i : Nat) : Bool :=
  let v:=node i
  (conflicts v.tuple).all fun a =>
    (v.assumptions.any fun b => decide (b.modulus=a.modulus ∧ b.residue≠a.residue)) ||
    (v.children.any fun j =>
      decide (j<i) && (node j).assumptions.all fun b => decide (b=a) || v.assumptions.any (fun c => decide (c = b)))

private theorem splitOr {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

/-- A checked finite descending decision graph covers every natural-number input.
The hypotheses bind only finite congruence checks; no primality assumption occurs here. -/
theorem accepted_covers (node : Nat→Node) (conflicts : Nat→List Condition) (root : Nat)
    (checked : ∀ i, i≤root → verifyNode node conflicts i = true)
    (initial : (node root).assumptions=[]) (n : Nat) :
    ∃ k, ∀ a ∈ conflicts k, ¬holds n a := by
  classical
  have walk (i : Nat) : i≤root → (∀ c ∈ (node i).assumptions, holds n c) →
      ∃ k, ∀ c ∈ conflicts k, ¬holds n c := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro bound assumptions
      rcases Classical.em (∀ c ∈ conflicts (node i).tuple, ¬holds n c) with good | good
      · exact ⟨_,good⟩
      have someHit : ∃ a, a ∈ conflicts (node i).tuple ∧ holds n a := by
        apply Classical.byContradiction
        intro none
        exact good (fun c mem hit => none ⟨c,mem,hit⟩)
      obtain ⟨a,amem,ahit⟩ := someHit
      have checker := checked i bound
      unfold verifyNode at checker
      have valid := List.all_eq_true.mp checker a amem
      rcases splitOr valid with collision | other
      · obtain ⟨b,bmem,cond⟩ := List.any_eq_true.mp collision
        obtain ⟨same,diff⟩ := of_decide_eq_true cond
        have bhit := assumptions b bmem
        unfold holds at ahit bhit
        rw [same] at bhit
        exact False.elim (diff (bhit.symm.trans ahit))
      · obtain ⟨j,_,covers⟩ := List.any_eq_true.mp other
        obtain ⟨lt,subs⟩ := splitAnd covers
        have prev : j<i := of_decide_eq_true lt
        apply ih j prev (by omega)
        intro b bmem
        have matchB := List.all_eq_true.mp subs b bmem
        rcases splitOr matchB with same | old
        · rw [of_decide_eq_true same]
          exact ahit
        · obtain ⟨c, mem, eq⟩ := List.any_eq_true.mp old
          exact (of_decide_eq_true eq) ▸ assumptions c mem
  apply walk root (Nat.le_refl _)
  intro c mem
  rw [initial] at mem
  exact False.elim (List.not_mem_nil mem)


#print axioms accepted_covers
end A154258.ResidueCertificate
