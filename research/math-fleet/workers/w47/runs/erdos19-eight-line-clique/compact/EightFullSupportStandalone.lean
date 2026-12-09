import Init
import Init.Data.List.Lemmas
import Init.Data.List.Perm
import Init.Data.List.Sort.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Std

/- Source module EightGraph -/
section
namespace Erdos19.EightGraph

/-- Edges are numbered 0 through 27, by increasing larger endpoint. A true
bit means disjointness of the corresponding pair of large lines. -/
def edge (a b : Nat) : Nat :=
  let j := max a b
  j*(j-1)/2 + min a b

abbrev Literal := Nat × Bool

def pairs : List (Nat × Nat) :=
  (List.range 8).flatMap fun j => (List.range j).map fun i => (i,j)

inductive Outcome where
  | cover (a b : Nat)
  | matching (a b c d e f : Nat)
  | triangleEdge (a b c d e : Nat)
  | four (a b c d : Nat)
  | cycle (a b c d e : Nat)

def Outcome.vertices : Outcome → List Nat
  | .cover a b => [a,b]
  | .matching a b c d e f => [a,b,c,d,e,f]
  | .triangleEdge a b c d e => [a,b,c,d,e]
  | .four a b c d => [a,b,c,d]
  | .cycle a b c d e => [a,b,c,d,e]

def Outcome.valid (w : Outcome) : Bool :=
  w.vertices.all (· < 8) && decide w.vertices.Nodup

def Outcome.required : Outcome → List Literal
  | .cover a b =>
    (pairs.filter fun p => p.1!=a && p.1!=b && p.2!=a && p.2!=b).map
      fun p => (edge p.1 p.2,false)
  | .matching a b c d e f => [edge a b,edge c d,edge e f].map (·,true)
  | .triangleEdge a b c d e => [edge a b,edge b c,edge c a,edge d e].map (·,true)
  | .four a b c d => [edge a b,edge a c,edge a d,edge b c,edge b d,edge c d].map (·,true)
  | .cycle a b c d e =>
    let cycle := [edge a b,edge b c,edge c d,edge d e,edge e a]
    pairs.map fun p => (edge p.1 p.2,cycle.contains (edge p.1 p.2))

def Holds (g : Nat → Bool) (facts : List Literal) : Prop :=
  ∀ p ∈ facts, g p.1 = p.2

inductive Tree where
  | leaf (w : Outcome)
  | fork (i : Nat) (no yes : Tree)

def Tree.check : Tree → List Literal → Bool
  | .leaf w, facts => w.valid && w.required.all facts.contains
  | .fork i no yes, facts => no.check ((i,false)::facts) && yes.check ((i,true)::facts)

private theorem holds_cons {g : Nat → Bool} {facts : List Literal} (good : Holds g facts)
    {i : Nat} {b : Bool} (value : g i=b) : Holds g ((i,b)::facts) := by
  intro p hp
  rcases List.mem_cons.mp hp with h|h
  · subst p
    exact value
  · exact good p h

theorem Tree.sound (t : Tree) (g : Nat → Bool) (facts : List Literal)
    (pass : t.check facts=true) (known : Holds g facts) :
    ∃ w : Outcome, w.valid=true ∧ Holds g w.required := by
  induction t generalizing facts with
  | leaf w =>
    change (w.valid && w.required.all facts.contains) = true at pass
    obtain ⟨valid,covered⟩ := Bool.and_eq_true_iff.mp pass
    refine ⟨w,valid,?_⟩
    intro p hp
    exact known p (List.contains_iff_mem.mp (List.all_eq_true.mp covered p hp))
  | fork i no yes ln ly =>
    change (no.check ((i,false)::facts) && yes.check ((i,true)::facts)) = true at pass
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
    cases h : g i with
    | false => exact ln _ left (holds_cons known h)
    | true => exact ly _ right (holds_cons known h)

/-- Two disjoint edges are numbered 01 and 23. An outside edge between
vertices 4 through 7 would immediately give three disjoint pairs. -/
def normalized : List Literal :=
  [(edge 0 1,true),(edge 2 3,true),(edge 4 5,false),(edge 4 6,false),
   (edge 4 7,false),(edge 5 6,false),(edge 5 7,false),(edge 6 7,false)]

private def branch0 : Tree :=
  (.fork 8 (.fork 12 (.fork 17 (.fork 23 (.fork 1 (.leaf (.cover 1 3)) (.fork 7 (.fork 11 (.fork 16 (.fork 22 (.fork 2 (.leaf (.cover 0 3)) (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.fork 3 (.leaf (.cover 1 2)) (.fork 4 (.leaf (.cover 0 2)) (.leaf (.four 0 1 2 3)))) (.leaf (.triangleEdge 0 1 2 3 7))) (.leaf (.triangleEdge 0 1 2 3 6))) (.leaf (.triangleEdge 0 1 2 3 5))) (.leaf (.triangleEdge 0 1 2 3 4)))) (.fork 2 (.fork 3 (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.leaf (.cover 1 2)) (.fork 4 (.leaf (.cycle 0 1 7 3 2)) (.leaf (.triangleEdge 1 3 7 0 2)))) (.leaf (.matching 0 2 3 6 1 7))) (.leaf (.matching 0 2 3 5 1 7))) (.leaf (.matching 0 2 3 4 1 7))) (.leaf (.triangleEdge 0 2 3 1 7))) (.fork 9 (.fork 13 (.fork 18 (.fork 3 (.fork 24 (.leaf (.cover 1 2)) (.leaf (.triangleEdge 0 1 2 3 7))) (.leaf (.triangleEdge 0 2 3 1 7))) (.leaf (.matching 0 2 3 6 1 7))) (.leaf (.matching 0 2 3 5 1 7))) (.leaf (.matching 0 2 3 4 1 7))))) (.fork 2 (.fork 22 (.fork 3 (.fork 9 (.fork 13 (.fork 24 (.fork 18 (.leaf (.cover 1 2)) (.fork 4 (.leaf (.cycle 0 1 6 3 2)) (.leaf (.triangleEdge 1 3 6 0 2)))) (.leaf (.matching 0 2 1 6 3 7))) (.leaf (.matching 0 2 3 5 1 6))) (.leaf (.matching 0 2 3 4 1 6))) (.leaf (.triangleEdge 0 2 3 1 6))) (.fork 3 (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.leaf (.cover 1 2)) (.leaf (.matching 0 2 1 6 3 7))) (.leaf (.matching 0 2 3 6 1 7))) (.leaf (.matching 0 2 3 5 1 6))) (.leaf (.matching 0 2 3 4 1 6))) (.leaf (.triangleEdge 0 2 3 1 6)))) (.fork 9 (.fork 13 (.fork 24 (.fork 3 (.fork 18 (.leaf (.cover 1 2)) (.leaf (.triangleEdge 0 1 2 3 6))) (.leaf (.triangleEdge 0 2 3 1 6))) (.leaf (.matching 0 2 1 6 3 7))) (.leaf (.matching 0 2 3 5 1 6))) (.leaf (.matching 0 2 3 4 1 6))))) (.fork 9 (.fork 3 (.fork 18 (.fork 24 (.fork 13 (.leaf (.cover 1 2)) (.fork 2 (.fork 4 (.fork 16 (.fork 22 (.leaf (.cycle 0 1 5 3 2)) (.leaf (.matching 0 2 3 5 1 7))) (.leaf (.matching 0 2 3 5 1 6))) (.leaf (.triangleEdge 1 3 5 0 2))) (.leaf (.triangleEdge 0 1 2 3 5)))) (.leaf (.matching 0 2 1 5 3 7))) (.leaf (.matching 0 2 1 5 3 6))) (.leaf (.triangleEdge 0 2 3 1 5))) (.leaf (.matching 0 2 3 4 1 5)))) (.fork 3 (.fork 13 (.fork 18 (.fork 24 (.fork 9 (.leaf (.cover 1 2)) (.fork 2 (.fork 4 (.fork 11 (.fork 16 (.fork 22 (.leaf (.cycle 0 1 4 3 2)) (.leaf (.matching 0 2 3 4 1 7))) (.leaf (.matching 0 2 3 4 1 6))) (.leaf (.matching 0 2 3 4 1 5))) (.leaf (.triangleEdge 1 3 4 0 2))) (.leaf (.triangleEdge 0 1 2 3 4)))) (.leaf (.matching 0 2 1 4 3 7))) (.leaf (.matching 0 2 1 4 3 6))) (.leaf (.matching 0 2 1 4 3 5))) (.leaf (.triangleEdge 0 2 3 1 4))))) (.fork 1 (.fork 24 (.fork 9 (.fork 13 (.fork 18 (.fork 3 (.leaf (.cover 1 2)) (.fork 4 (.fork 7 (.fork 11 (.fork 16 (.fork 22 (.leaf (.cover 0 2)) (.fork 2 (.leaf (.cycle 0 1 7 2 3)) (.leaf (.triangleEdge 1 2 7 0 3)))) (.leaf (.matching 0 3 1 6 2 7))) (.leaf (.matching 0 3 1 5 2 7))) (.leaf (.matching 0 3 1 4 2 7))) (.leaf (.triangleEdge 0 1 3 2 7)))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 3 4 2 7))) (.leaf (.triangleEdge 2 3 7 0 1))) (.fork 24 (.fork 9 (.fork 13 (.fork 18 (.fork 3 (.leaf (.cover 1 2)) (.fork 7 (.fork 11 (.fork 16 (.fork 4 (.fork 22 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 0 2 3 1 7))) (.leaf (.triangleEdge 0 1 3 2 7))) (.leaf (.matching 0 3 1 6 2 7))) (.leaf (.matching 0 3 1 5 2 7))) (.leaf (.matching 0 3 1 4 2 7)))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 3 4 2 7))) (.leaf (.triangleEdge 2 3 7 0 1))))) (.fork 23 (.fork 1 (.fork 18 (.fork 9 (.fork 13 (.fork 24 (.fork 3 (.leaf (.cover 1 2)) (.fork 4 (.fork 7 (.fork 11 (.fork 22 (.fork 16 (.leaf (.cover 0 2)) (.fork 2 (.leaf (.cycle 0 1 6 2 3)) (.leaf (.triangleEdge 1 2 6 0 3)))) (.leaf (.matching 0 3 2 6 1 7))) (.leaf (.matching 0 3 1 5 2 6))) (.leaf (.matching 0 3 1 4 2 6))) (.leaf (.triangleEdge 0 1 3 2 6)))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6))) (.leaf (.triangleEdge 2 3 6 0 1))) (.fork 18 (.fork 9 (.fork 13 (.fork 24 (.fork 3 (.leaf (.cover 1 2)) (.fork 7 (.fork 11 (.fork 22 (.fork 4 (.fork 16 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 0 2 3 1 6))) (.leaf (.triangleEdge 0 1 3 2 6))) (.leaf (.matching 0 3 2 6 1 7))) (.leaf (.matching 0 3 1 5 2 6))) (.leaf (.matching 0 3 1 4 2 6)))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6))) (.leaf (.triangleEdge 2 3 6 0 1)))) (.fork 18 (.fork 24 (.fork 9 (.fork 13 (.fork 3 (.leaf (.cover 1 2)) (.fork 7 (.fork 11 (.fork 4 (.fork 16 (.fork 22 (.leaf (.cover 0 2)) (.leaf (.matching 0 3 2 6 1 7))) (.leaf (.matching 0 3 1 6 2 7))) (.leaf (.triangleEdge 0 1 3 2 6))) (.leaf (.matching 0 3 1 5 2 6))) (.leaf (.matching 0 3 1 4 2 6)))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 0 1 3 6 2 7))))) (.fork 13 (.fork 18 (.fork 24 (.fork 9 (.fork 3 (.leaf (.cover 1 2)) (.fork 7 (.fork 4 (.fork 16 (.fork 22 (.fork 11 (.leaf (.cover 0 2)) (.fork 1 (.fork 2 (.fork 17 (.fork 23 (.leaf (.cycle 0 1 5 2 3)) (.leaf (.matching 0 3 1 5 2 7))) (.leaf (.matching 0 3 1 5 2 6))) (.leaf (.triangleEdge 1 2 5 0 3))) (.leaf (.triangleEdge 0 2 3 1 5)))) (.leaf (.matching 0 3 2 5 1 7))) (.leaf (.matching 0 3 2 5 1 6))) (.leaf (.triangleEdge 0 1 3 2 5))) (.leaf (.matching 0 3 1 4 2 5)))) (.leaf (.matching 0 1 3 4 2 5))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.triangleEdge 2 3 5 0 1)))) (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.fork 3 (.leaf (.cover 1 2)) (.fork 4 (.fork 11 (.fork 16 (.fork 22 (.fork 7 (.leaf (.cover 0 2)) (.fork 1 (.fork 2 (.fork 12 (.fork 17 (.fork 23 (.leaf (.cycle 0 1 4 2 3)) (.leaf (.matching 0 3 1 4 2 7))) (.leaf (.matching 0 3 1 4 2 6))) (.leaf (.matching 0 3 1 4 2 5))) (.leaf (.triangleEdge 1 2 4 0 3))) (.leaf (.triangleEdge 0 2 3 1 4)))) (.leaf (.matching 0 3 2 4 1 7))) (.leaf (.matching 0 3 2 4 1 6))) (.leaf (.matching 0 3 2 4 1 5))) (.leaf (.triangleEdge 0 1 3 2 4)))) (.leaf (.matching 0 1 2 4 3 7))) (.leaf (.matching 0 1 2 4 3 6))) (.leaf (.matching 0 1 2 4 3 5))) (.leaf (.triangleEdge 2 3 4 0 1))))

private def branch1 : Tree :=
  (.fork 8 (.fork 12 (.fork 17 (.fork 23 (.fork 1 (.fork 22 (.fork 7 (.fork 11 (.fork 16 (.fork 2 (.leaf (.cover 0 3)) (.fork 4 (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.leaf (.cover 0 2)) (.fork 3 (.leaf (.cycle 0 1 2 3 7)) (.leaf (.triangleEdge 0 3 7 1 2)))) (.leaf (.matching 1 2 3 6 0 7))) (.leaf (.matching 1 2 3 5 0 7))) (.leaf (.matching 1 2 3 4 0 7))) (.leaf (.triangleEdge 1 2 3 0 7)))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.matching 2 3 1 4 0 7))) (.leaf (.triangleEdge 0 1 7 2 3))) (.fork 22 (.fork 7 (.fork 11 (.fork 16 (.fork 2 (.leaf (.cover 0 3)) (.fork 9 (.fork 13 (.fork 18 (.fork 4 (.fork 24 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 0 1 2 3 7))) (.leaf (.triangleEdge 1 2 3 0 7))) (.leaf (.matching 1 2 3 6 0 7))) (.leaf (.matching 1 2 3 5 0 7))) (.leaf (.matching 1 2 3 4 0 7)))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.matching 2 3 1 4 0 7))) (.leaf (.triangleEdge 0 1 7 2 3)))) (.fork 1 (.fork 7 (.fork 11 (.fork 16 (.fork 22 (.fork 2 (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.fork 4 (.leaf (.cover 0 2)) (.fork 3 (.leaf (.cycle 0 1 3 2 7)) (.leaf (.triangleEdge 0 1 3 2 7)))) (.leaf (.triangleEdge 2 3 7 0 1))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 3 4 2 7))) (.fork 9 (.fork 13 (.fork 18 (.fork 4 (.fork 24 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 2 3 7 0 1))) (.leaf (.triangleEdge 1 2 3 0 7))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 3 4 2 7)))) (.leaf (.triangleEdge 0 1 7 2 3))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.matching 2 3 1 4 0 7))) (.fork 7 (.fork 11 (.fork 16 (.fork 22 (.fork 2 (.fork 9 (.fork 13 (.fork 18 (.fork 4 (.fork 24 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 2 3 7 0 1))) (.leaf (.triangleEdge 0 2 7 1 3))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 3 4 2 7))) (.fork 9 (.fork 13 (.fork 18 (.fork 4 (.fork 24 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 0 1 2 3 7))) (.leaf (.triangleEdge 0 2 7 1 3))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 3 4 2 7)))) (.leaf (.triangleEdge 0 1 7 2 3))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.matching 2 3 1 4 0 7))))) (.fork 18 (.fork 9 (.fork 13 (.fork 24 (.fork 3 (.fork 7 (.fork 11 (.fork 22 (.fork 4 (.fork 16 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 1 3 2 6 0 7))) (.leaf (.triangleEdge 0 1 7 2 3))) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.matching 2 3 1 4 0 7))) (.fork 7 (.fork 11 (.fork 22 (.fork 4 (.fork 16 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 1 3 2 6 0 7))) (.leaf (.matching 0 3 2 6 1 7))) (.leaf (.matching 0 3 1 5 2 6))) (.leaf (.matching 0 3 1 4 2 6)))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6))) (.leaf (.triangleEdge 2 3 6 0 1)))) (.fork 13 (.fork 18 (.fork 9 (.fork 24 (.fork 3 (.fork 7 (.fork 22 (.fork 16 (.fork 4 (.fork 11 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.matching 1 3 2 5 0 7))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.triangleEdge 0 1 7 2 3))) (.leaf (.matching 2 3 1 4 0 7))) (.fork 7 (.fork 22 (.fork 16 (.fork 4 (.fork 11 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.matching 1 3 2 5 0 7))) (.leaf (.matching 0 3 2 5 1 6))) (.leaf (.matching 0 3 2 5 1 7))) (.leaf (.matching 0 3 1 4 2 5)))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 3 4 2 5))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.triangleEdge 2 3 5 0 1)))) (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.fork 3 (.fork 22 (.fork 11 (.fork 16 (.fork 4 (.fork 7 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 4 0 7))) (.leaf (.matching 1 3 2 4 0 7))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.triangleEdge 0 1 7 2 3))) (.fork 22 (.fork 11 (.fork 16 (.fork 4 (.fork 7 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 4 0 7))) (.leaf (.matching 1 3 2 4 0 7))) (.leaf (.matching 0 3 2 4 1 6))) (.leaf (.matching 0 3 2 4 1 5))) (.leaf (.matching 0 3 2 4 1 7)))) (.leaf (.matching 0 1 2 4 3 7))) (.leaf (.matching 0 1 2 4 3 6))) (.leaf (.matching 0 1 2 4 3 5))) (.leaf (.triangleEdge 2 3 4 0 1))))

private def branch2 : Tree :=
  (.fork 8 (.fork 12 (.fork 23 (.fork 17 (.fork 1 (.fork 16 (.fork 7 (.fork 11 (.fork 22 (.fork 2 (.leaf (.cover 0 3)) (.fork 4 (.fork 9 (.fork 13 (.fork 24 (.fork 18 (.leaf (.cover 0 2)) (.fork 3 (.leaf (.cycle 0 1 2 3 6)) (.leaf (.triangleEdge 0 3 6 1 2)))) (.leaf (.matching 1 2 0 6 3 7))) (.leaf (.matching 1 2 3 5 0 6))) (.leaf (.matching 1 2 3 4 0 6))) (.leaf (.triangleEdge 1 2 3 0 6)))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 6))) (.leaf (.triangleEdge 0 1 6 2 3))) (.fork 16 (.fork 7 (.fork 11 (.fork 22 (.fork 2 (.leaf (.cover 0 3)) (.fork 9 (.fork 13 (.fork 24 (.fork 4 (.fork 18 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 0 1 2 3 6))) (.leaf (.triangleEdge 1 2 3 0 6))) (.leaf (.matching 1 2 0 6 3 7))) (.leaf (.matching 1 2 3 5 0 6))) (.leaf (.matching 1 2 3 4 0 6)))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 6))) (.leaf (.triangleEdge 0 1 6 2 3)))) (.fork 1 (.fork 7 (.fork 11 (.fork 22 (.fork 16 (.fork 2 (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.fork 4 (.leaf (.cover 0 2)) (.fork 3 (.leaf (.cycle 0 1 3 2 6)) (.leaf (.triangleEdge 0 1 3 2 6)))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.triangleEdge 2 3 6 0 1))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6))) (.fork 9 (.fork 13 (.fork 24 (.fork 4 (.fork 18 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 2 3 6 0 1))) (.leaf (.triangleEdge 1 2 3 0 6))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6)))) (.leaf (.triangleEdge 0 1 6 2 3))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 6))) (.fork 7 (.fork 11 (.fork 22 (.fork 16 (.fork 2 (.fork 9 (.fork 13 (.fork 24 (.fork 4 (.fork 18 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 2 3 6 0 1))) (.leaf (.triangleEdge 0 2 6 1 3))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6))) (.fork 9 (.fork 13 (.fork 24 (.fork 4 (.fork 18 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 0 1 2 3 6))) (.leaf (.triangleEdge 0 2 6 1 3))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6)))) (.leaf (.triangleEdge 0 1 6 2 3))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 6))))) (.fork 24 (.fork 9 (.fork 13 (.fork 18 (.fork 3 (.fork 7 (.fork 11 (.fork 16 (.fork 4 (.fork 22 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 1 3 0 6 2 7))) (.leaf (.triangleEdge 0 1 6 2 3))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 6))) (.fork 7 (.fork 11 (.fork 16 (.fork 4 (.fork 22 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 1 3 0 6 2 7))) (.leaf (.matching 0 3 1 6 2 7))) (.leaf (.matching 0 3 1 5 2 7))) (.leaf (.matching 0 3 1 4 2 7)))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 3 4 2 7))) (.leaf (.triangleEdge 2 3 7 0 1)))) (.fork 13 (.fork 24 (.fork 9 (.fork 18 (.fork 3 (.fork 7 (.fork 16 (.fork 22 (.fork 4 (.fork 11 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 1 3 2 5 0 6))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.triangleEdge 0 1 6 2 3))) (.leaf (.matching 2 3 1 4 0 6))) (.fork 7 (.fork 16 (.fork 22 (.fork 4 (.fork 11 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 1 3 2 5 0 6))) (.leaf (.matching 0 3 2 5 1 7))) (.leaf (.matching 0 3 2 5 1 6))) (.leaf (.matching 0 3 1 4 2 5)))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 0 1 3 4 2 5))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.triangleEdge 2 3 5 0 1)))) (.fork 9 (.fork 13 (.fork 24 (.fork 18 (.fork 3 (.fork 16 (.fork 11 (.fork 22 (.fork 4 (.fork 7 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 4 0 6))) (.leaf (.matching 1 3 2 4 0 6))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.triangleEdge 0 1 6 2 3))) (.fork 16 (.fork 11 (.fork 22 (.fork 4 (.fork 7 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 4 0 6))) (.leaf (.matching 1 3 2 4 0 6))) (.leaf (.matching 0 3 2 4 1 7))) (.leaf (.matching 0 3 2 4 1 5))) (.leaf (.matching 0 3 2 4 1 6)))) (.leaf (.matching 0 1 2 4 3 6))) (.leaf (.matching 0 1 2 4 3 7))) (.leaf (.matching 0 1 2 4 3 5))) (.leaf (.triangleEdge 2 3 4 0 1))))

private def branch3 : Tree :=
  (.fork 8 (.fork 12 (.fork 17 (.fork 23 (.fork 16 (.fork 22 (.fork 7 (.fork 11 (.fork 2 (.leaf (.cover 0 3)) (.fork 9 (.fork 13 (.fork 4 (.fork 18 (.fork 24 (.leaf (.cover 0 2)) (.leaf (.matching 1 2 0 6 3 7))) (.leaf (.matching 1 2 3 6 0 7))) (.leaf (.triangleEdge 1 2 3 0 6))) (.leaf (.matching 1 2 3 5 0 6))) (.leaf (.matching 1 2 3 4 0 6)))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 6))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 6 0 7))) (.fork 16 (.fork 7 (.fork 11 (.fork 22 (.fork 2 (.fork 9 (.fork 13 (.fork 24 (.fork 4 (.fork 18 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 1 3 0 6 2 7))) (.leaf (.triangleEdge 2 3 7 0 1))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 3 4 2 7))) (.fork 9 (.fork 13 (.fork 4 (.fork 24 (.fork 18 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 1 2 0 6 3 7))) (.leaf (.matching 1 3 0 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 3 4 2 7)))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 6))) (.leaf (.matching 2 3 1 6 0 7)))) (.fork 23 (.fork 22 (.fork 7 (.fork 11 (.fork 16 (.fork 2 (.fork 9 (.fork 13 (.fork 18 (.fork 4 (.fork 24 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 1 3 2 6 0 7))) (.leaf (.triangleEdge 2 3 6 0 1))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6))) (.fork 9 (.fork 13 (.fork 4 (.fork 18 (.fork 24 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 1 2 3 6 0 7))) (.leaf (.matching 1 3 2 6 0 7))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6)))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 6))) (.leaf (.matching 2 3 0 6 1 7))) (.fork 7 (.fork 11 (.fork 16 (.fork 22 (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.fork 4 (.leaf (.cover 0 2)) (.leaf (.matching 1 3 0 6 2 7))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 3 4 2 6))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 6))))) (.fork 13 (.fork 9 (.fork 18 (.fork 24 (.fork 7 (.fork 16 (.fork 22 (.fork 4 (.fork 11 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 1 3 2 5 0 6))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 2 3 1 4 0 6))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 0 1 3 4 2 5))) (.leaf (.triangleEdge 2 3 5 0 1)))) (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.fork 16 (.fork 22 (.fork 11 (.fork 4 (.fork 7 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 4 0 6))) (.leaf (.matching 1 3 2 4 0 6))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 0 6 1 7))) (.leaf (.matching 2 3 1 6 0 7))) (.leaf (.matching 0 1 2 4 3 7))) (.leaf (.matching 0 1 2 4 3 6))) (.leaf (.matching 0 1 2 4 3 5))) (.leaf (.triangleEdge 2 3 4 0 1))))

private def branch4 : Tree :=
  (.fork 23 (.fork 12 (.fork 11 (.fork 16 (.fork 22 (.fork 7 (.fork 2 (.leaf (.cover 0 3)) (.fork 9 (.fork 4 (.fork 18 (.fork 24 (.fork 13 (.leaf (.cover 0 2)) (.fork 1 (.fork 3 (.fork 15 (.fork 21 (.leaf (.cycle 0 1 2 3 5)) (.leaf (.matching 1 2 3 5 0 7))) (.leaf (.matching 1 2 3 5 0 6))) (.leaf (.triangleEdge 0 3 5 1 2))) (.leaf (.triangleEdge 0 1 2 3 5)))) (.leaf (.matching 1 2 0 5 3 7))) (.leaf (.matching 1 2 0 5 3 6))) (.leaf (.triangleEdge 1 2 3 0 5))) (.leaf (.matching 1 2 3 4 0 5)))) (.leaf (.matching 2 3 1 4 0 5))) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.matching 2 3 0 5 1 6))) (.leaf (.triangleEdge 0 1 5 2 3))) (.fork 15 (.fork 21 (.fork 1 (.fork 7 (.fork 16 (.fork 22 (.fork 11 (.fork 2 (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.fork 4 (.leaf (.cover 0 2)) (.fork 3 (.leaf (.cycle 0 1 3 2 5)) (.leaf (.triangleEdge 0 1 3 2 5)))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.triangleEdge 2 3 5 0 1))) (.leaf (.matching 0 1 3 4 2 5))) (.fork 9 (.fork 18 (.fork 24 (.fork 4 (.fork 13 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 2 3 5 0 1))) (.leaf (.triangleEdge 1 2 3 0 5))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 0 1 3 4 2 5)))) (.leaf (.triangleEdge 0 1 5 2 3))) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.matching 2 3 0 5 1 6))) (.leaf (.matching 2 3 1 4 0 5))) (.fork 7 (.fork 16 (.fork 22 (.fork 11 (.fork 2 (.fork 9 (.fork 18 (.fork 24 (.fork 4 (.fork 13 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 2 3 5 0 1))) (.leaf (.triangleEdge 0 2 5 1 3))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 0 1 3 4 2 5))) (.fork 9 (.fork 18 (.fork 24 (.fork 4 (.fork 13 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 0 1 2 3 5))) (.leaf (.triangleEdge 0 2 5 1 3))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 0 1 3 4 2 5)))) (.leaf (.triangleEdge 0 1 5 2 3))) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.matching 2 3 0 5 1 6))) (.leaf (.matching 2 3 1 4 0 5)))) (.fork 22 (.fork 7 (.fork 16 (.fork 11 (.fork 2 (.fork 9 (.fork 18 (.fork 13 (.fork 4 (.fork 24 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 1 3 2 5 0 7))) (.leaf (.triangleEdge 2 3 5 0 1))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 0 1 3 4 2 5))) (.fork 9 (.fork 18 (.fork 4 (.fork 13 (.fork 24 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 1 2 3 5 0 7))) (.leaf (.matching 1 3 2 5 0 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 0 1 3 4 2 5)))) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.matching 2 3 0 5 1 6))) (.leaf (.matching 2 3 1 4 0 5))) (.leaf (.matching 2 3 0 5 1 7)))) (.fork 16 (.fork 22 (.fork 7 (.fork 11 (.fork 2 (.fork 9 (.fork 13 (.fork 24 (.fork 4 (.fork 18 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 1 3 2 5 0 6))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.triangleEdge 2 3 5 0 1))) (.leaf (.matching 0 1 3 4 2 5))) (.fork 9 (.fork 24 (.fork 4 (.fork 13 (.fork 18 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 1 2 3 5 0 6))) (.leaf (.matching 1 3 2 5 0 6))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 3 4 2 5)))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 5))) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.matching 2 3 0 5 1 6))))) (.fork 12 (.fork 11 (.fork 16 (.fork 7 (.fork 22 (.fork 2 (.fork 9 (.fork 24 (.fork 18 (.fork 4 (.fork 13 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 1 3 0 5 2 7))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.triangleEdge 2 3 7 0 1))) (.leaf (.matching 0 1 3 4 2 7))) (.fork 9 (.fork 24 (.fork 18 (.fork 4 (.fork 13 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 1 3 0 5 2 7))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 1 2 0 5 3 7))) (.leaf (.matching 0 1 3 4 2 7)))) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.matching 2 3 1 4 0 5))) (.leaf (.matching 2 3 0 5 1 6))) (.leaf (.triangleEdge 0 1 5 2 3))) (.fork 15 (.fork 21 (.fork 24 (.fork 9 (.fork 18 (.fork 13 (.fork 3 (.fork 7 (.fork 16 (.fork 11 (.fork 4 (.fork 22 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.matching 1 3 0 5 2 7))) (.leaf (.triangleEdge 0 1 5 2 3))) (.leaf (.matching 2 3 0 5 1 6))) (.leaf (.matching 2 3 1 4 0 5))) (.fork 7 (.fork 16 (.fork 4 (.fork 11 (.fork 22 (.leaf (.cover 0 2)) (.leaf (.matching 0 3 2 5 1 7))) (.leaf (.matching 0 3 1 5 2 7))) (.leaf (.matching 1 3 0 5 2 7))) (.leaf (.matching 0 3 2 5 1 6))) (.leaf (.matching 0 3 1 4 2 5)))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 0 1 3 4 2 5))) (.leaf (.matching 0 1 2 5 3 7))) (.fork 7 (.fork 16 (.fork 11 (.fork 22 (.fork 9 (.fork 18 (.fork 13 (.fork 24 (.fork 4 (.leaf (.cover 0 2)) (.leaf (.matching 1 3 0 5 2 7))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 0 1 3 4 2 5))) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.matching 2 3 1 5 0 7))) (.leaf (.matching 2 3 0 5 1 6))) (.leaf (.matching 2 3 1 4 0 5)))) (.fork 16 (.fork 7 (.fork 11 (.fork 22 (.fork 9 (.fork 24 (.fork 13 (.fork 4 (.fork 18 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.matching 1 3 0 5 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 3 4 2 5))) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.matching 2 3 1 5 0 6))) (.leaf (.matching 2 3 1 4 0 5))) (.leaf (.matching 2 3 0 5 1 6))))))

private def branch5 : Tree :=
  (.fork 7 (.fork 11 (.fork 22 (.fork 16 (.fork 9 (.fork 18 (.fork 24 (.fork 4 (.fork 13 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 1 3 0 5 2 6))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.triangleEdge 2 3 6 0 1))) (.leaf (.matching 0 1 3 4 2 6))) (.leaf (.matching 2 3 0 5 1 6))) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.triangleEdge 0 1 5 2 3))) (.leaf (.matching 2 3 1 4 0 5)))

private def branch6 : Tree :=
  (.fork 18 (.fork 24 (.fork 13 (.fork 11 (.fork 16 (.fork 22 (.fork 4 (.fork 7 (.leaf (.cover 0 2)) (.leaf (.matching 2 3 1 4 0 5))) (.leaf (.matching 1 3 2 4 0 5))) (.leaf (.matching 2 3 0 5 1 7))) (.leaf (.matching 2 3 0 5 1 6))) (.leaf (.triangleEdge 0 1 5 2 3))) (.leaf (.matching 0 1 2 4 3 5))) (.leaf (.matching 0 1 2 4 3 7))) (.leaf (.matching 0 1 2 4 3 6)))

private def branch7 : Tree :=
  (.fork 22 (.fork 12 (.fork 17 (.fork 23 (.fork 2 (.fork 8 (.leaf (.cover 0 3)) (.fork 9 (.fork 13 (.fork 18 (.fork 24 (.fork 4 (.leaf (.cover 0 2)) (.fork 1 (.fork 3 (.fork 10 (.fork 15 (.fork 21 (.leaf (.cycle 0 1 3 2 4)) (.leaf (.matching 1 3 2 4 0 7))) (.leaf (.matching 1 3 2 4 0 6))) (.leaf (.matching 1 3 2 4 0 5))) (.leaf (.triangleEdge 0 1 3 2 4))) (.leaf (.triangleEdge 0 2 4 1 3)))) (.leaf (.matching 0 1 2 4 3 7))) (.leaf (.matching 0 1 2 4 3 6))) (.leaf (.matching 0 1 2 4 3 5))) (.leaf (.triangleEdge 2 3 4 0 1)))) (.fork 8 (.fork 4 (.fork 13 (.fork 18 (.fork 24 (.fork 9 (.leaf (.cover 0 2)) (.fork 1 (.fork 3 (.fork 10 (.fork 15 (.fork 21 (.leaf (.cycle 0 1 2 3 4)) (.leaf (.matching 1 2 3 4 0 7))) (.leaf (.matching 1 2 3 4 0 6))) (.leaf (.matching 1 2 3 4 0 5))) (.leaf (.triangleEdge 0 3 4 1 2))) (.leaf (.triangleEdge 0 1 2 3 4)))) (.leaf (.matching 1 2 0 4 3 7))) (.leaf (.matching 1 2 0 4 3 6))) (.leaf (.matching 1 2 0 4 3 5))) (.leaf (.triangleEdge 1 2 3 0 4))) (.fork 13 (.fork 18 (.fork 24 (.fork 4 (.fork 9 (.leaf (.cover 0 2)) (.leaf (.triangleEdge 2 3 4 0 1))) (.leaf (.triangleEdge 1 2 3 0 4))) (.leaf (.matching 0 1 2 4 3 7))) (.leaf (.matching 0 1 2 4 3 6))) (.leaf (.matching 0 1 2 4 3 5))))) (.fork 2 (.fork 8 (.fork 24 (.fork 13 (.fork 18 (.fork 4 (.fork 9 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 3 4 2 7))) (.leaf (.matching 1 3 0 4 2 7))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.triangleEdge 2 3 7 0 1))) (.fork 24 (.fork 13 (.fork 18 (.fork 9 (.fork 4 (.leaf (.cover 0 2)) (.leaf (.matching 1 3 0 4 2 7))) (.leaf (.matching 0 1 3 4 2 7))) (.leaf (.matching 0 1 2 4 3 6))) (.leaf (.matching 0 1 2 4 3 5))) (.leaf (.matching 0 1 2 4 3 7)))) (.fork 24 (.fork 13 (.fork 18 (.fork 4 (.fork 9 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 3 4 2 7))) (.leaf (.matching 1 3 0 4 2 7))) (.leaf (.matching 0 1 3 6 2 7))) (.leaf (.matching 0 1 3 5 2 7))) (.leaf (.matching 1 2 0 4 3 7))))) (.fork 18 (.fork 24 (.fork 13 (.fork 4 (.fork 9 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 3 4 2 6))) (.leaf (.matching 1 3 0 4 2 6))) (.leaf (.matching 0 1 3 5 2 6))) (.leaf (.matching 0 1 2 6 3 7))) (.leaf (.triangleEdge 2 3 6 0 1)))) (.fork 13 (.fork 18 (.fork 24 (.fork 4 (.fork 9 (.leaf (.cover 0 2)) (.leaf (.matching 0 1 3 4 2 5))) (.leaf (.matching 1 3 0 4 2 5))) (.leaf (.matching 0 1 2 5 3 7))) (.leaf (.matching 0 1 2 5 3 6))) (.leaf (.triangleEdge 2 3 5 0 1)))) (.leaf (.matching 2 3 0 4 1 7)))

def certificate : Tree := (.fork 6 (.fork 10 (.fork 15 (.fork 21 branch0 branch1) (.fork 21 branch2 branch3)) (.fork 8 (.fork 17 branch4 branch5) (.fork 9 branch6 (.leaf (.triangleEdge 2 3 4 0 1))))) (.fork 7 (.fork 11 (.fork 16 branch7 (.leaf (.matching 2 3 0 4 1 6))) (.leaf (.matching 2 3 0 4 1 5))) (.leaf (.triangleEdge 0 1 4 2 3))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_pass : certificate.check normalized=true := by decide +kernel

theorem normalized_eight_graph_classification (g : Nat → Bool) (h : Holds g normalized) :
    ∃ w : Outcome, w.valid=true ∧ Holds g w.required :=
  certificate.sound g normalized normalized_pass h

end Erdos19.EightGraph
end

/- Source module AllEightGraphs -/
section
namespace Erdos19.EightGraph

def ValidOrder (order : List Nat) : Bool :=
  order.length == 8 && decide order.Nodup && order.all (· < 8) &&
    (List.range 8).all order.contains

/-- Read a disjointness bit after giving the eight large lines new indices. -/
def originalEdge (order : List Nat) (k : Nat) : Nat :=
  let ends := (pairs[k]?).getD (0,0)
  edge ((order[ends.1]?).getD 0) ((order[ends.2]?).getD 0)

def relabel (g : Nat → Bool) (order : List Nat) (k : Nat) := g (originalEdge order k)

inductive FirstStep where
  | direct (w : Outcome)
  | renumber (order : List Nat)

def FirstStep.required : FirstStep → List Literal
  | .direct w => w.required
  | .renumber order => normalized.map fun p => (originalEdge order p.1,p.2)

def FirstStep.valid : FirstStep → Bool
  | .direct w => w.valid
  | .renumber order => ValidOrder order

inductive Setup where
  | leaf (target : FirstStep)
  | fork (k : Nat) (no yes : Setup)

def Setup.check : Setup → List Literal → Bool
  | .leaf target, facts => target.valid && target.required.all facts.contains
  | .fork k no yes, facts => no.check ((k,false)::facts) && yes.check ((k,true)::facts)

theorem Setup.sound (t : Setup) (g : Nat → Bool) (facts : List Literal)
    (pass : t.check facts=true) (known : Holds g facts) :
    ∃ w : FirstStep, w.valid=true ∧ Holds g w.required := by
  induction t generalizing facts with
  | leaf w =>
    change (w.valid && w.required.all facts.contains) = true at pass
    obtain ⟨valid,covered⟩ := Bool.and_eq_true_iff.mp pass
    refine ⟨w,valid,?_⟩
    intro p hp
    exact known p (List.contains_iff_mem.mp (List.all_eq_true.mp covered p hp))
  | fork k no yes ln ly =>
    change (no.check ((k,false)::facts) && yes.check ((k,true)::facts)) = true at pass
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
    have append {b : Bool} (value : g k=b) : Holds g ((k,b)::facts) := by
      intro p hp
      rcases List.mem_cons.mp hp with h|h
      · subst p
        exact value
      · exact known p h
    cases h : g k with
    | false => exact ln _ left (append h)
    | true => exact ly _ right (append h)

private def prepare0 : Setup :=
  (.fork 6 (.fork 7 (.fork 8 (.fork 9 (.fork 10 (.fork 11 (.fork 12 (.fork 13 (.fork 14 (.fork 15 (.fork 16 (.fork 17 (.fork 18 (.fork 19 (.fork 20 (.fork 21 (.fork 22 (.fork 23 (.fork 24 (.fork 25 (.fork 26 (.fork 27 (.leaf (.direct (.cover 0 1))) (.leaf (.direct (.cover 6 7)))) (.leaf (.direct (.cover 5 7)))) (.leaf (.direct (.cover 4 7)))) (.leaf (.direct (.cover 3 7)))) (.leaf (.direct (.cover 2 7)))) (.leaf (.direct (.cover 1 7)))) (.leaf (.direct (.cover 0 7)))) (.fork 21 (.fork 22 (.fork 23 (.fork 24 (.fork 25 (.leaf (.direct (.cover 5 6))) (.leaf (.renumber [5,6,4,7,0,1,2,3]))) (.leaf (.renumber [5,6,3,7,0,1,2,4]))) (.leaf (.renumber [5,6,2,7,0,1,3,4]))) (.leaf (.renumber [5,6,1,7,0,2,3,4]))) (.leaf (.renumber [5,6,0,7,1,2,3,4])))) (.fork 21 (.fork 22 (.fork 23 (.fork 24 (.fork 26 (.leaf (.direct (.cover 4 6))) (.leaf (.renumber [4,6,5,7,0,1,2,3]))) (.leaf (.renumber [4,6,3,7,0,1,2,5]))) (.leaf (.renumber [4,6,2,7,0,1,3,5]))) (.leaf (.renumber [4,6,1,7,0,2,3,5]))) (.leaf (.renumber [4,6,0,7,1,2,3,5])))) (.fork 21 (.fork 22 (.fork 23 (.fork 25 (.fork 26 (.leaf (.direct (.cover 3 6))) (.leaf (.renumber [3,6,5,7,0,1,2,4]))) (.leaf (.renumber [3,6,4,7,0,1,2,5]))) (.leaf (.renumber [3,6,2,7,0,1,4,5]))) (.leaf (.renumber [3,6,1,7,0,2,4,5]))) (.leaf (.renumber [3,6,0,7,1,2,4,5])))) (.fork 21 (.fork 22 (.fork 24 (.fork 25 (.fork 26 (.leaf (.direct (.cover 2 6))) (.leaf (.renumber [2,6,5,7,0,1,3,4]))) (.leaf (.renumber [2,6,4,7,0,1,3,5]))) (.leaf (.renumber [2,6,3,7,0,1,4,5]))) (.leaf (.renumber [2,6,1,7,0,3,4,5]))) (.leaf (.renumber [2,6,0,7,1,3,4,5])))) (.fork 21 (.fork 23 (.fork 24 (.fork 25 (.fork 26 (.leaf (.direct (.cover 1 6))) (.leaf (.renumber [1,6,5,7,0,2,3,4]))) (.leaf (.renumber [1,6,4,7,0,2,3,5]))) (.leaf (.renumber [1,6,3,7,0,2,4,5]))) (.leaf (.renumber [1,6,2,7,0,3,4,5]))) (.leaf (.renumber [1,6,0,7,2,3,4,5])))) (.fork 22 (.fork 23 (.fork 24 (.fork 25 (.fork 26 (.leaf (.direct (.cover 0 6))) (.leaf (.renumber [0,6,5,7,1,2,3,4]))) (.leaf (.renumber [0,6,4,7,1,2,3,5]))) (.leaf (.renumber [0,6,3,7,1,2,4,5]))) (.leaf (.renumber [0,6,2,7,1,3,4,5]))) (.leaf (.renumber [0,6,1,7,2,3,4,5])))) (.fork 15 (.fork 16 (.fork 17 (.fork 18 (.fork 21 (.fork 22 (.fork 23 (.fork 24 (.fork 27 (.leaf (.direct (.cover 4 5))) (.leaf (.renumber [4,5,6,7,0,1,2,3]))) (.leaf (.renumber [4,5,3,7,0,1,2,6]))) (.leaf (.renumber [4,5,2,7,0,1,3,6]))) (.leaf (.renumber [4,5,1,7,0,2,3,6]))) (.leaf (.renumber [4,5,0,7,1,2,3,6]))) (.fork 21 (.fork 22 (.fork 23 (.leaf (.renumber [4,5,3,6,0,1,2,7])) (.leaf (.direct (.matching 4 5 3 6 2 7)))) (.leaf (.direct (.matching 4 5 3 6 1 7)))) (.leaf (.direct (.matching 4 5 3 6 0 7))))) (.fork 21 (.fork 22 (.fork 24 (.leaf (.renumber [4,5,2,6,0,1,3,7])) (.leaf (.direct (.matching 4 5 2 6 3 7)))) (.leaf (.direct (.matching 4 5 2 6 1 7)))) (.leaf (.direct (.matching 4 5 2 6 0 7))))) (.fork 21 (.fork 23 (.fork 24 (.leaf (.renumber [4,5,1,6,0,2,3,7])) (.leaf (.direct (.matching 4 5 1 6 3 7)))) (.leaf (.direct (.matching 4 5 1 6 2 7)))) (.leaf (.direct (.matching 4 5 1 6 0 7))))) (.fork 22 (.fork 23 (.fork 24 (.leaf (.renumber [4,5,0,6,1,2,3,7])) (.leaf (.direct (.matching 4 5 0 6 3 7)))) (.leaf (.direct (.matching 4 5 0 6 2 7)))) (.leaf (.direct (.matching 4 5 0 6 1 7)))))) (.fork 15 (.fork 16 (.fork 17 (.fork 19 (.fork 21 (.fork 22 (.fork 23 (.fork 25 (.fork 27 (.leaf (.direct (.cover 3 5))) (.leaf (.renumber [3,5,6,7,0,1,2,4]))) (.leaf (.renumber [3,5,4,7,0,1,2,6]))) (.leaf (.renumber [3,5,2,7,0,1,4,6]))) (.leaf (.renumber [3,5,1,7,0,2,4,6]))) (.leaf (.renumber [3,5,0,7,1,2,4,6]))) (.fork 21 (.fork 22 (.fork 23 (.leaf (.renumber [3,5,4,6,0,1,2,7])) (.leaf (.direct (.matching 3 5 4 6 2 7)))) (.leaf (.direct (.matching 3 5 4 6 1 7)))) (.leaf (.direct (.matching 3 5 4 6 0 7))))) (.fork 21 (.fork 22 (.fork 25 (.leaf (.renumber [3,5,2,6,0,1,4,7])) (.leaf (.direct (.matching 3 5 2 6 4 7)))) (.leaf (.direct (.matching 3 5 2 6 1 7)))) (.leaf (.direct (.matching 3 5 2 6 0 7))))) (.fork 21 (.fork 23 (.fork 25 (.leaf (.renumber [3,5,1,6,0,2,4,7])) (.leaf (.direct (.matching 3 5 1 6 4 7)))) (.leaf (.direct (.matching 3 5 1 6 2 7)))) (.leaf (.direct (.matching 3 5 1 6 0 7))))) (.fork 22 (.fork 23 (.fork 25 (.leaf (.renumber [3,5,0,6,1,2,4,7])) (.leaf (.direct (.matching 3 5 0 6 4 7)))) (.leaf (.direct (.matching 3 5 0 6 2 7)))) (.leaf (.direct (.matching 3 5 0 6 1 7)))))) (.fork 15 (.fork 16 (.fork 18 (.fork 19 (.fork 21 (.fork 22 (.fork 24 (.fork 25 (.fork 27 (.leaf (.direct (.cover 2 5))) (.leaf (.renumber [2,5,6,7,0,1,3,4]))) (.leaf (.renumber [2,5,4,7,0,1,3,6]))) (.leaf (.renumber [2,5,3,7,0,1,4,6]))) (.leaf (.renumber [2,5,1,7,0,3,4,6]))) (.leaf (.renumber [2,5,0,7,1,3,4,6]))) (.fork 21 (.fork 22 (.fork 24 (.leaf (.renumber [2,5,4,6,0,1,3,7])) (.leaf (.direct (.matching 2 5 4 6 3 7)))) (.leaf (.direct (.matching 2 5 4 6 1 7)))) (.leaf (.direct (.matching 2 5 4 6 0 7))))) (.fork 21 (.fork 22 (.fork 25 (.leaf (.renumber [2,5,3,6,0,1,4,7])) (.leaf (.direct (.matching 2 5 3 6 4 7)))) (.leaf (.direct (.matching 2 5 3 6 1 7)))) (.leaf (.direct (.matching 2 5 3 6 0 7))))) (.fork 21 (.fork 24 (.fork 25 (.leaf (.renumber [2,5,1,6,0,3,4,7])) (.leaf (.direct (.matching 2 5 1 6 4 7)))) (.leaf (.direct (.matching 2 5 1 6 3 7)))) (.leaf (.direct (.matching 2 5 1 6 0 7))))) (.fork 22 (.fork 24 (.fork 25 (.leaf (.renumber [2,5,0,6,1,3,4,7])) (.leaf (.direct (.matching 2 5 0 6 4 7)))) (.leaf (.direct (.matching 2 5 0 6 3 7)))) (.leaf (.direct (.matching 2 5 0 6 1 7)))))) (.fork 15 (.fork 17 (.fork 18 (.fork 19 (.fork 21 (.fork 23 (.fork 24 (.fork 25 (.fork 27 (.leaf (.direct (.cover 1 5))) (.leaf (.renumber [1,5,6,7,0,2,3,4]))) (.leaf (.renumber [1,5,4,7,0,2,3,6]))) (.leaf (.renumber [1,5,3,7,0,2,4,6]))) (.leaf (.renumber [1,5,2,7,0,3,4,6]))) (.leaf (.renumber [1,5,0,7,2,3,4,6]))) (.fork 21 (.fork 23 (.fork 24 (.leaf (.renumber [1,5,4,6,0,2,3,7])) (.leaf (.direct (.matching 1 5 4 6 3 7)))) (.leaf (.direct (.matching 1 5 4 6 2 7)))) (.leaf (.direct (.matching 1 5 4 6 0 7))))) (.fork 21 (.fork 23 (.fork 25 (.leaf (.renumber [1,5,3,6,0,2,4,7])) (.leaf (.direct (.matching 1 5 3 6 4 7)))) (.leaf (.direct (.matching 1 5 3 6 2 7)))) (.leaf (.direct (.matching 1 5 3 6 0 7))))) (.fork 21 (.fork 24 (.fork 25 (.leaf (.renumber [1,5,2,6,0,3,4,7])) (.leaf (.direct (.matching 1 5 2 6 4 7)))) (.leaf (.direct (.matching 1 5 2 6 3 7)))) (.leaf (.direct (.matching 1 5 2 6 0 7))))) (.fork 23 (.fork 24 (.fork 25 (.leaf (.renumber [1,5,0,6,2,3,4,7])) (.leaf (.direct (.matching 1 5 0 6 4 7)))) (.leaf (.direct (.matching 1 5 0 6 3 7)))) (.leaf (.direct (.matching 1 5 0 6 2 7)))))) (.fork 16 (.fork 17 (.fork 18 (.fork 19 (.fork 22 (.fork 23 (.fork 24 (.fork 25 (.fork 27 (.leaf (.direct (.cover 0 5))) (.leaf (.renumber [0,5,6,7,1,2,3,4]))) (.leaf (.renumber [0,5,4,7,1,2,3,6]))) (.leaf (.renumber [0,5,3,7,1,2,4,6]))) (.leaf (.renumber [0,5,2,7,1,3,4,6]))) (.leaf (.renumber [0,5,1,7,2,3,4,6]))) (.fork 22 (.fork 23 (.fork 24 (.leaf (.renumber [0,5,4,6,1,2,3,7])) (.leaf (.direct (.matching 0 5 4 6 3 7)))) (.leaf (.direct (.matching 0 5 4 6 2 7)))) (.leaf (.direct (.matching 0 5 4 6 1 7))))) (.fork 22 (.fork 23 (.fork 25 (.leaf (.renumber [0,5,3,6,1,2,4,7])) (.leaf (.direct (.matching 0 5 3 6 4 7)))) (.leaf (.direct (.matching 0 5 3 6 2 7)))) (.leaf (.direct (.matching 0 5 3 6 1 7))))) (.fork 22 (.fork 24 (.fork 25 (.leaf (.renumber [0,5,2,6,1,3,4,7])) (.leaf (.direct (.matching 0 5 2 6 4 7)))) (.leaf (.direct (.matching 0 5 2 6 3 7)))) (.leaf (.direct (.matching 0 5 2 6 1 7))))) (.fork 23 (.fork 24 (.fork 25 (.leaf (.renumber [0,5,1,6,2,3,4,7])) (.leaf (.direct (.matching 0 5 1 6 4 7)))) (.leaf (.direct (.matching 0 5 1 6 3 7)))) (.leaf (.direct (.matching 0 5 1 6 2 7)))))) (.fork 10 (.fork 11 (.fork 12 (.fork 15 (.fork 16 (.fork 17 (.fork 20 (.fork 21 (.fork 22 (.fork 23 (.fork 26 (.fork 27 (.leaf (.direct (.cover 3 4))) (.leaf (.renumber [3,4,6,7,0,1,2,5]))) (.leaf (.renumber [3,4,5,7,0,1,2,6]))) (.leaf (.renumber [3,4,2,7,0,1,5,6]))) (.leaf (.renumber [3,4,1,7,0,2,5,6]))) (.leaf (.renumber [3,4,0,7,1,2,5,6]))) (.fork 21 (.fork 22 (.fork 23 (.leaf (.renumber [3,4,5,6,0,1,2,7])) (.leaf (.direct (.matching 3 4 5 6 2 7)))) (.leaf (.direct (.matching 3 4 5 6 1 7)))) (.leaf (.direct (.matching 3 4 5 6 0 7))))) (.fork 21 (.fork 22 (.fork 26 (.leaf (.renumber [3,4,2,6,0,1,5,7])) (.leaf (.direct (.matching 3 4 2 6 5 7)))) (.leaf (.direct (.matching 3 4 2 6 1 7)))) (.leaf (.direct (.matching 3 4 2 6 0 7))))) (.fork 21 (.fork 23 (.fork 26 (.leaf (.renumber [3,4,1,6,0,2,5,7])) (.leaf (.direct (.matching 3 4 1 6 5 7)))) (.leaf (.direct (.matching 3 4 1 6 2 7)))) (.leaf (.direct (.matching 3 4 1 6 0 7))))) (.fork 22 (.fork 23 (.fork 26 (.leaf (.renumber [3,4,0,6,1,2,5,7])) (.leaf (.direct (.matching 3 4 0 6 5 7)))) (.leaf (.direct (.matching 3 4 0 6 2 7)))) (.leaf (.direct (.matching 3 4 0 6 1 7))))) (.fork 15 (.fork 16 (.fork 21 (.fork 22 (.fork 27 (.leaf (.renumber [3,4,2,5,0,1,6,7])) (.leaf (.direct (.matching 3 4 2 5 6 7)))) (.leaf (.direct (.matching 3 4 2 5 1 7)))) (.leaf (.direct (.matching 3 4 2 5 0 7)))) (.leaf (.direct (.matching 3 4 2 5 1 6)))) (.leaf (.direct (.matching 3 4 2 5 0 6))))) (.fork 15 (.fork 17 (.fork 21 (.fork 23 (.fork 27 (.leaf (.renumber [3,4,1,5,0,2,6,7])) (.leaf (.direct (.matching 3 4 1 5 6 7)))) (.leaf (.direct (.matching 3 4 1 5 2 7)))) (.leaf (.direct (.matching 3 4 1 5 0 7)))) (.leaf (.direct (.matching 3 4 1 5 2 6)))) (.leaf (.direct (.matching 3 4 1 5 0 6))))) (.fork 16 (.fork 17 (.fork 22 (.fork 23 (.fork 27 (.leaf (.renumber [3,4,0,5,1,2,6,7])) (.leaf (.direct (.matching 3 4 0 5 6 7)))) (.leaf (.direct (.matching 3 4 0 5 2 7)))) (.leaf (.direct (.matching 3 4 0 5 1 7)))) (.leaf (.direct (.matching 3 4 0 5 2 6)))) (.leaf (.direct (.matching 3 4 0 5 1 6)))))) (.fork 10 (.fork 11 (.fork 13 (.fork 15 (.fork 16 (.fork 18 (.fork 20 (.fork 21 (.fork 22 (.fork 24 (.fork 26 (.fork 27 (.leaf (.direct (.cover 2 4))) (.leaf (.renumber [2,4,6,7,0,1,3,5]))) (.leaf (.renumber [2,4,5,7,0,1,3,6]))) (.leaf (.renumber [2,4,3,7,0,1,5,6]))) (.leaf (.renumber [2,4,1,7,0,3,5,6]))) (.leaf (.renumber [2,4,0,7,1,3,5,6]))) (.fork 21 (.fork 22 (.fork 24 (.leaf (.renumber [2,4,5,6,0,1,3,7])) (.leaf (.direct (.matching 2 4 5 6 3 7)))) (.leaf (.direct (.matching 2 4 5 6 1 7)))) (.leaf (.direct (.matching 2 4 5 6 0 7))))) (.fork 21 (.fork 22 (.fork 26 (.leaf (.renumber [2,4,3,6,0,1,5,7])) (.leaf (.direct (.matching 2 4 3 6 5 7)))) (.leaf (.direct (.matching 2 4 3 6 1 7)))) (.leaf (.direct (.matching 2 4 3 6 0 7))))) (.fork 21 (.fork 24 (.fork 26 (.leaf (.renumber [2,4,1,6,0,3,5,7])) (.leaf (.direct (.matching 2 4 1 6 5 7)))) (.leaf (.direct (.matching 2 4 1 6 3 7)))) (.leaf (.direct (.matching 2 4 1 6 0 7))))) (.fork 22 (.fork 24 (.fork 26 (.leaf (.renumber [2,4,0,6,1,3,5,7])) (.leaf (.direct (.matching 2 4 0 6 5 7)))) (.leaf (.direct (.matching 2 4 0 6 3 7)))) (.leaf (.direct (.matching 2 4 0 6 1 7))))) (.fork 15 (.fork 16 (.fork 21 (.fork 22 (.fork 27 (.leaf (.renumber [2,4,3,5,0,1,6,7])) (.leaf (.direct (.matching 2 4 3 5 6 7)))) (.leaf (.direct (.matching 2 4 3 5 1 7)))) (.leaf (.direct (.matching 2 4 3 5 0 7)))) (.leaf (.direct (.matching 2 4 3 5 1 6)))) (.leaf (.direct (.matching 2 4 3 5 0 6))))) (.fork 15 (.fork 18 (.fork 21 (.fork 24 (.fork 27 (.leaf (.renumber [2,4,1,5,0,3,6,7])) (.leaf (.direct (.matching 2 4 1 5 6 7)))) (.leaf (.direct (.matching 2 4 1 5 3 7)))) (.leaf (.direct (.matching 2 4 1 5 0 7)))) (.leaf (.direct (.matching 2 4 1 5 3 6)))) (.leaf (.direct (.matching 2 4 1 5 0 6))))) (.fork 16 (.fork 18 (.fork 22 (.fork 24 (.fork 27 (.leaf (.renumber [2,4,0,5,1,3,6,7])) (.leaf (.direct (.matching 2 4 0 5 6 7)))) (.leaf (.direct (.matching 2 4 0 5 3 7)))) (.leaf (.direct (.matching 2 4 0 5 1 7)))) (.leaf (.direct (.matching 2 4 0 5 3 6)))) (.leaf (.direct (.matching 2 4 0 5 1 6)))))) (.fork 10 (.fork 12 (.fork 13 (.fork 15 (.fork 17 (.fork 18 (.fork 20 (.fork 21 (.fork 23 (.fork 24 (.fork 26 (.fork 27 (.leaf (.direct (.cover 1 4))) (.leaf (.renumber [1,4,6,7,0,2,3,5]))) (.leaf (.renumber [1,4,5,7,0,2,3,6]))) (.leaf (.renumber [1,4,3,7,0,2,5,6]))) (.leaf (.renumber [1,4,2,7,0,3,5,6]))) (.leaf (.renumber [1,4,0,7,2,3,5,6]))) (.fork 21 (.fork 23 (.fork 24 (.leaf (.renumber [1,4,5,6,0,2,3,7])) (.leaf (.direct (.matching 1 4 5 6 3 7)))) (.leaf (.direct (.matching 1 4 5 6 2 7)))) (.leaf (.direct (.matching 1 4 5 6 0 7))))) (.fork 21 (.fork 23 (.fork 26 (.leaf (.renumber [1,4,3,6,0,2,5,7])) (.leaf (.direct (.matching 1 4 3 6 5 7)))) (.leaf (.direct (.matching 1 4 3 6 2 7)))) (.leaf (.direct (.matching 1 4 3 6 0 7))))) (.fork 21 (.fork 24 (.fork 26 (.leaf (.renumber [1,4,2,6,0,3,5,7])) (.leaf (.direct (.matching 1 4 2 6 5 7)))) (.leaf (.direct (.matching 1 4 2 6 3 7)))) (.leaf (.direct (.matching 1 4 2 6 0 7))))) (.fork 23 (.fork 24 (.fork 26 (.leaf (.renumber [1,4,0,6,2,3,5,7])) (.leaf (.direct (.matching 1 4 0 6 5 7)))) (.leaf (.direct (.matching 1 4 0 6 3 7)))) (.leaf (.direct (.matching 1 4 0 6 2 7))))) (.fork 15 (.fork 17 (.fork 21 (.fork 23 (.fork 27 (.leaf (.renumber [1,4,3,5,0,2,6,7])) (.leaf (.direct (.matching 1 4 3 5 6 7)))) (.leaf (.direct (.matching 1 4 3 5 2 7)))) (.leaf (.direct (.matching 1 4 3 5 0 7)))) (.leaf (.direct (.matching 1 4 3 5 2 6)))) (.leaf (.direct (.matching 1 4 3 5 0 6))))) (.fork 15 (.fork 18 (.fork 21 (.fork 24 (.fork 27 (.leaf (.renumber [1,4,2,5,0,3,6,7])) (.leaf (.direct (.matching 1 4 2 5 6 7)))) (.leaf (.direct (.matching 1 4 2 5 3 7)))) (.leaf (.direct (.matching 1 4 2 5 0 7)))) (.leaf (.direct (.matching 1 4 2 5 3 6)))) (.leaf (.direct (.matching 1 4 2 5 0 6))))) (.fork 17 (.fork 18 (.fork 23 (.fork 24 (.fork 27 (.leaf (.renumber [1,4,0,5,2,3,6,7])) (.leaf (.direct (.matching 1 4 0 5 6 7)))) (.leaf (.direct (.matching 1 4 0 5 3 7)))) (.leaf (.direct (.matching 1 4 0 5 2 7)))) (.leaf (.direct (.matching 1 4 0 5 3 6)))) (.leaf (.direct (.matching 1 4 0 5 2 6)))))) (.fork 11 (.fork 12 (.fork 13 (.fork 16 (.fork 17 (.fork 18 (.fork 20 (.fork 22 (.fork 23 (.fork 24 (.fork 26 (.fork 27 (.leaf (.direct (.cover 0 4))) (.leaf (.renumber [0,4,6,7,1,2,3,5]))) (.leaf (.renumber [0,4,5,7,1,2,3,6]))) (.leaf (.renumber [0,4,3,7,1,2,5,6]))) (.leaf (.renumber [0,4,2,7,1,3,5,6]))) (.leaf (.renumber [0,4,1,7,2,3,5,6]))) (.fork 22 (.fork 23 (.fork 24 (.leaf (.renumber [0,4,5,6,1,2,3,7])) (.leaf (.direct (.matching 0 4 5 6 3 7)))) (.leaf (.direct (.matching 0 4 5 6 2 7)))) (.leaf (.direct (.matching 0 4 5 6 1 7))))) (.fork 22 (.fork 23 (.fork 26 (.leaf (.renumber [0,4,3,6,1,2,5,7])) (.leaf (.direct (.matching 0 4 3 6 5 7)))) (.leaf (.direct (.matching 0 4 3 6 2 7)))) (.leaf (.direct (.matching 0 4 3 6 1 7))))) (.fork 22 (.fork 24 (.fork 26 (.leaf (.renumber [0,4,2,6,1,3,5,7])) (.leaf (.direct (.matching 0 4 2 6 5 7)))) (.leaf (.direct (.matching 0 4 2 6 3 7)))) (.leaf (.direct (.matching 0 4 2 6 1 7))))) (.fork 23 (.fork 24 (.fork 26 (.leaf (.renumber [0,4,1,6,2,3,5,7])) (.leaf (.direct (.matching 0 4 1 6 5 7)))) (.leaf (.direct (.matching 0 4 1 6 3 7)))) (.leaf (.direct (.matching 0 4 1 6 2 7))))) (.fork 16 (.fork 17 (.fork 22 (.fork 23 (.fork 27 (.leaf (.renumber [0,4,3,5,1,2,6,7])) (.leaf (.direct (.matching 0 4 3 5 6 7)))) (.leaf (.direct (.matching 0 4 3 5 2 7)))) (.leaf (.direct (.matching 0 4 3 5 1 7)))) (.leaf (.direct (.matching 0 4 3 5 2 6)))) (.leaf (.direct (.matching 0 4 3 5 1 6))))) (.fork 16 (.fork 18 (.fork 22 (.fork 24 (.fork 27 (.leaf (.renumber [0,4,2,5,1,3,6,7])) (.leaf (.direct (.matching 0 4 2 5 6 7)))) (.leaf (.direct (.matching 0 4 2 5 3 7)))) (.leaf (.direct (.matching 0 4 2 5 1 7)))) (.leaf (.direct (.matching 0 4 2 5 3 6)))) (.leaf (.direct (.matching 0 4 2 5 1 6))))) (.fork 17 (.fork 18 (.fork 23 (.fork 24 (.fork 27 (.leaf (.renumber [0,4,1,5,2,3,6,7])) (.leaf (.direct (.matching 0 4 1 5 6 7)))) (.leaf (.direct (.matching 0 4 1 5 3 7)))) (.leaf (.direct (.matching 0 4 1 5 2 7)))) (.leaf (.direct (.matching 0 4 1 5 3 6)))) (.leaf (.direct (.matching 0 4 1 5 2 6))))))

private def prepare1 : Setup :=
  (.fork 6 (.fork 7 (.fork 10 (.fork 11 (.fork 14 (.fork 15 (.fork 16 (.fork 19 (.fork 20 (.fork 21 (.fork 22 (.fork 25 (.fork 26 (.fork 27 (.leaf (.direct (.cover 2 3))) (.leaf (.renumber [2,3,6,7,0,1,4,5]))) (.leaf (.renumber [2,3,5,7,0,1,4,6]))) (.leaf (.renumber [2,3,4,7,0,1,5,6]))) (.leaf (.renumber [2,3,1,7,0,4,5,6]))) (.leaf (.renumber [2,3,0,7,1,4,5,6]))) (.fork 21 (.fork 22 (.fork 25 (.leaf (.renumber [2,3,5,6,0,1,4,7])) (.leaf (.direct (.matching 2 3 5 6 4 7)))) (.leaf (.direct (.matching 2 3 5 6 1 7)))) (.leaf (.direct (.matching 2 3 5 6 0 7))))) (.fork 21 (.fork 22 (.fork 26 (.leaf (.renumber [2,3,4,6,0,1,5,7])) (.leaf (.direct (.matching 2 3 4 6 5 7)))) (.leaf (.direct (.matching 2 3 4 6 1 7)))) (.leaf (.direct (.matching 2 3 4 6 0 7))))) (.fork 21 (.fork 25 (.fork 26 (.leaf (.renumber [2,3,1,6,0,4,5,7])) (.leaf (.direct (.matching 2 3 1 6 5 7)))) (.leaf (.direct (.matching 2 3 1 6 4 7)))) (.leaf (.direct (.matching 2 3 1 6 0 7))))) (.fork 22 (.fork 25 (.fork 26 (.leaf (.renumber [2,3,0,6,1,4,5,7])) (.leaf (.direct (.matching 2 3 0 6 5 7)))) (.leaf (.direct (.matching 2 3 0 6 4 7)))) (.leaf (.direct (.matching 2 3 0 6 1 7))))) (.fork 15 (.fork 16 (.fork 21 (.fork 22 (.fork 27 (.leaf (.renumber [2,3,4,5,0,1,6,7])) (.leaf (.direct (.matching 2 3 4 5 6 7)))) (.leaf (.direct (.matching 2 3 4 5 1 7)))) (.leaf (.direct (.matching 2 3 4 5 0 7)))) (.leaf (.direct (.matching 2 3 4 5 1 6)))) (.leaf (.direct (.matching 2 3 4 5 0 6))))) (.fork 15 (.fork 19 (.fork 21 (.fork 25 (.fork 27 (.leaf (.renumber [2,3,1,5,0,4,6,7])) (.leaf (.direct (.matching 2 3 1 5 6 7)))) (.leaf (.direct (.matching 2 3 1 5 4 7)))) (.leaf (.direct (.matching 2 3 1 5 0 7)))) (.leaf (.direct (.matching 2 3 1 5 4 6)))) (.leaf (.direct (.matching 2 3 1 5 0 6))))) (.fork 16 (.fork 19 (.fork 22 (.fork 25 (.fork 27 (.leaf (.renumber [2,3,0,5,1,4,6,7])) (.leaf (.direct (.matching 2 3 0 5 6 7)))) (.leaf (.direct (.matching 2 3 0 5 4 7)))) (.leaf (.direct (.matching 2 3 0 5 1 7)))) (.leaf (.direct (.matching 2 3 0 5 4 6)))) (.leaf (.direct (.matching 2 3 0 5 1 6))))) (.fork 10 (.fork 15 (.fork 20 (.fork 21 (.fork 26 (.fork 27 (.leaf (.renumber [2,3,1,4,0,5,6,7])) (.leaf (.direct (.matching 2 3 1 4 6 7)))) (.leaf (.direct (.matching 2 3 1 4 5 7)))) (.leaf (.direct (.matching 2 3 1 4 0 7)))) (.leaf (.direct (.matching 2 3 1 4 5 6)))) (.leaf (.direct (.matching 2 3 1 4 0 6)))) (.leaf (.direct (.matching 2 3 1 4 0 5))))) (.fork 11 (.fork 16 (.fork 20 (.fork 22 (.fork 26 (.fork 27 (.leaf (.renumber [2,3,0,4,1,5,6,7])) (.leaf (.direct (.matching 2 3 0 4 6 7)))) (.leaf (.direct (.matching 2 3 0 4 5 7)))) (.leaf (.direct (.matching 2 3 0 4 1 7)))) (.leaf (.direct (.matching 2 3 0 4 5 6)))) (.leaf (.direct (.matching 2 3 0 4 1 6)))) (.leaf (.direct (.matching 2 3 0 4 1 5)))))

private def prepare2 : Setup :=
  (.fork 8 (.fork 10 (.fork 12 (.fork 14 (.fork 15 (.fork 17 (.fork 19 (.fork 20 (.fork 21 (.fork 23 (.fork 25 (.fork 26 (.fork 27 (.leaf (.direct (.cover 1 3))) (.leaf (.renumber [1,3,6,7,0,2,4,5]))) (.leaf (.renumber [1,3,5,7,0,2,4,6]))) (.leaf (.renumber [1,3,4,7,0,2,5,6]))) (.leaf (.renumber [1,3,2,7,0,4,5,6]))) (.leaf (.renumber [1,3,0,7,2,4,5,6]))) (.fork 21 (.fork 23 (.fork 25 (.leaf (.renumber [1,3,5,6,0,2,4,7])) (.leaf (.direct (.matching 1 3 5 6 4 7)))) (.leaf (.direct (.matching 1 3 5 6 2 7)))) (.leaf (.direct (.matching 1 3 5 6 0 7))))) (.fork 21 (.fork 23 (.fork 26 (.leaf (.renumber [1,3,4,6,0,2,5,7])) (.leaf (.direct (.matching 1 3 4 6 5 7)))) (.leaf (.direct (.matching 1 3 4 6 2 7)))) (.leaf (.direct (.matching 1 3 4 6 0 7))))) (.fork 21 (.fork 25 (.fork 26 (.leaf (.renumber [1,3,2,6,0,4,5,7])) (.leaf (.direct (.matching 1 3 2 6 5 7)))) (.leaf (.direct (.matching 1 3 2 6 4 7)))) (.leaf (.direct (.matching 1 3 2 6 0 7))))) (.fork 23 (.fork 25 (.fork 26 (.leaf (.renumber [1,3,0,6,2,4,5,7])) (.leaf (.direct (.matching 1 3 0 6 5 7)))) (.leaf (.direct (.matching 1 3 0 6 4 7)))) (.leaf (.direct (.matching 1 3 0 6 2 7))))) (.fork 15 (.fork 17 (.fork 21 (.fork 23 (.fork 27 (.leaf (.renumber [1,3,4,5,0,2,6,7])) (.leaf (.direct (.matching 1 3 4 5 6 7)))) (.leaf (.direct (.matching 1 3 4 5 2 7)))) (.leaf (.direct (.matching 1 3 4 5 0 7)))) (.leaf (.direct (.matching 1 3 4 5 2 6)))) (.leaf (.direct (.matching 1 3 4 5 0 6))))) (.fork 15 (.fork 19 (.fork 21 (.fork 25 (.fork 27 (.leaf (.renumber [1,3,2,5,0,4,6,7])) (.leaf (.direct (.matching 1 3 2 5 6 7)))) (.leaf (.direct (.matching 1 3 2 5 4 7)))) (.leaf (.direct (.matching 1 3 2 5 0 7)))) (.leaf (.direct (.matching 1 3 2 5 4 6)))) (.leaf (.direct (.matching 1 3 2 5 0 6))))) (.fork 17 (.fork 19 (.fork 23 (.fork 25 (.fork 27 (.leaf (.renumber [1,3,0,5,2,4,6,7])) (.leaf (.direct (.matching 1 3 0 5 6 7)))) (.leaf (.direct (.matching 1 3 0 5 4 7)))) (.leaf (.direct (.matching 1 3 0 5 2 7)))) (.leaf (.direct (.matching 1 3 0 5 4 6)))) (.leaf (.direct (.matching 1 3 0 5 2 6))))) (.fork 10 (.fork 15 (.fork 20 (.fork 21 (.fork 26 (.fork 27 (.leaf (.renumber [1,3,2,4,0,5,6,7])) (.leaf (.direct (.matching 1 3 2 4 6 7)))) (.leaf (.direct (.matching 1 3 2 4 5 7)))) (.leaf (.direct (.matching 1 3 2 4 0 7)))) (.leaf (.direct (.matching 1 3 2 4 5 6)))) (.leaf (.direct (.matching 1 3 2 4 0 6)))) (.leaf (.direct (.matching 1 3 2 4 0 5)))))

private def prepare3 : Setup :=
  (.fork 12 (.fork 17 (.fork 20 (.fork 23 (.fork 26 (.fork 27 (.leaf (.renumber [1,3,0,4,2,5,6,7])) (.leaf (.direct (.matching 1 3 0 4 6 7)))) (.leaf (.direct (.matching 1 3 0 4 5 7)))) (.leaf (.direct (.matching 1 3 0 4 2 7)))) (.leaf (.direct (.matching 1 3 0 4 5 6)))) (.leaf (.direct (.matching 1 3 0 4 2 6)))) (.leaf (.direct (.matching 1 3 0 4 2 5))))

private def prepare4 : Setup :=
  (.fork 11 (.fork 12 (.fork 14 (.fork 16 (.fork 17 (.fork 19 (.fork 20 (.fork 22 (.fork 23 (.fork 25 (.fork 26 (.fork 27 (.leaf (.direct (.cover 0 3))) (.leaf (.renumber [0,3,6,7,1,2,4,5]))) (.leaf (.renumber [0,3,5,7,1,2,4,6]))) (.leaf (.renumber [0,3,4,7,1,2,5,6]))) (.leaf (.renumber [0,3,2,7,1,4,5,6]))) (.leaf (.renumber [0,3,1,7,2,4,5,6]))) (.fork 22 (.fork 23 (.fork 25 (.leaf (.renumber [0,3,5,6,1,2,4,7])) (.leaf (.direct (.matching 0 3 5 6 4 7)))) (.leaf (.direct (.matching 0 3 5 6 2 7)))) (.leaf (.direct (.matching 0 3 5 6 1 7))))) (.fork 22 (.fork 23 (.fork 26 (.leaf (.renumber [0,3,4,6,1,2,5,7])) (.leaf (.direct (.matching 0 3 4 6 5 7)))) (.leaf (.direct (.matching 0 3 4 6 2 7)))) (.leaf (.direct (.matching 0 3 4 6 1 7))))) (.fork 22 (.fork 25 (.fork 26 (.leaf (.renumber [0,3,2,6,1,4,5,7])) (.leaf (.direct (.matching 0 3 2 6 5 7)))) (.leaf (.direct (.matching 0 3 2 6 4 7)))) (.leaf (.direct (.matching 0 3 2 6 1 7))))) (.fork 23 (.fork 25 (.fork 26 (.leaf (.renumber [0,3,1,6,2,4,5,7])) (.leaf (.direct (.matching 0 3 1 6 5 7)))) (.leaf (.direct (.matching 0 3 1 6 4 7)))) (.leaf (.direct (.matching 0 3 1 6 2 7))))) (.fork 16 (.fork 17 (.fork 22 (.fork 23 (.fork 27 (.leaf (.renumber [0,3,4,5,1,2,6,7])) (.leaf (.direct (.matching 0 3 4 5 6 7)))) (.leaf (.direct (.matching 0 3 4 5 2 7)))) (.leaf (.direct (.matching 0 3 4 5 1 7)))) (.leaf (.direct (.matching 0 3 4 5 2 6)))) (.leaf (.direct (.matching 0 3 4 5 1 6))))) (.fork 16 (.fork 19 (.fork 22 (.fork 25 (.fork 27 (.leaf (.renumber [0,3,2,5,1,4,6,7])) (.leaf (.direct (.matching 0 3 2 5 6 7)))) (.leaf (.direct (.matching 0 3 2 5 4 7)))) (.leaf (.direct (.matching 0 3 2 5 1 7)))) (.leaf (.direct (.matching 0 3 2 5 4 6)))) (.leaf (.direct (.matching 0 3 2 5 1 6))))) (.fork 17 (.fork 19 (.fork 23 (.fork 25 (.fork 27 (.leaf (.renumber [0,3,1,5,2,4,6,7])) (.leaf (.direct (.matching 0 3 1 5 6 7)))) (.leaf (.direct (.matching 0 3 1 5 4 7)))) (.leaf (.direct (.matching 0 3 1 5 2 7)))) (.leaf (.direct (.matching 0 3 1 5 4 6)))) (.leaf (.direct (.matching 0 3 1 5 2 6)))))

private def prepare5 : Setup :=
  (.fork 11 (.fork 16 (.fork 20 (.fork 22 (.fork 26 (.fork 27 (.leaf (.renumber [0,3,2,4,1,5,6,7])) (.leaf (.direct (.matching 0 3 2 4 6 7)))) (.leaf (.direct (.matching 0 3 2 4 5 7)))) (.leaf (.direct (.matching 0 3 2 4 1 7)))) (.leaf (.direct (.matching 0 3 2 4 5 6)))) (.leaf (.direct (.matching 0 3 2 4 1 6)))) (.leaf (.direct (.matching 0 3 2 4 1 5))))

private def prepare6 : Setup :=
  (.fork 17 (.fork 20 (.fork 23 (.fork 26 (.fork 27 (.leaf (.renumber [0,3,1,4,2,5,6,7])) (.leaf (.direct (.matching 0 3 1 4 6 7)))) (.leaf (.direct (.matching 0 3 1 4 5 7)))) (.leaf (.direct (.matching 0 3 1 4 2 7)))) (.leaf (.direct (.matching 0 3 1 4 5 6)))) (.leaf (.direct (.matching 0 3 1 4 2 6))))

private def prepare7 : Setup :=
  (.fork 10 (.fork 13 (.fork 14 (.fork 15 (.fork 18 (.fork 19 (.fork 20 (.fork 21 (.fork 24 (.fork 25 (.fork 26 (.fork 27 (.leaf (.direct (.cover 1 2))) (.leaf (.renumber [1,2,6,7,0,3,4,5]))) (.leaf (.renumber [1,2,5,7,0,3,4,6]))) (.leaf (.renumber [1,2,4,7,0,3,5,6]))) (.leaf (.renumber [1,2,3,7,0,4,5,6]))) (.leaf (.renumber [1,2,0,7,3,4,5,6]))) (.fork 21 (.fork 24 (.fork 25 (.leaf (.renumber [1,2,5,6,0,3,4,7])) (.leaf (.direct (.matching 1 2 5 6 4 7)))) (.leaf (.direct (.matching 1 2 5 6 3 7)))) (.leaf (.direct (.matching 1 2 5 6 0 7))))) (.fork 21 (.fork 24 (.fork 26 (.leaf (.renumber [1,2,4,6,0,3,5,7])) (.leaf (.direct (.matching 1 2 4 6 5 7)))) (.leaf (.direct (.matching 1 2 4 6 3 7)))) (.leaf (.direct (.matching 1 2 4 6 0 7))))) (.fork 21 (.fork 25 (.fork 26 (.leaf (.renumber [1,2,3,6,0,4,5,7])) (.leaf (.direct (.matching 1 2 3 6 5 7)))) (.leaf (.direct (.matching 1 2 3 6 4 7)))) (.leaf (.direct (.matching 1 2 3 6 0 7))))) (.fork 24 (.fork 25 (.fork 26 (.leaf (.renumber [1,2,0,6,3,4,5,7])) (.leaf (.direct (.matching 1 2 0 6 5 7)))) (.leaf (.direct (.matching 1 2 0 6 4 7)))) (.leaf (.direct (.matching 1 2 0 6 3 7))))) (.fork 15 (.fork 18 (.fork 21 (.fork 24 (.fork 27 (.leaf (.renumber [1,2,4,5,0,3,6,7])) (.leaf (.direct (.matching 1 2 4 5 6 7)))) (.leaf (.direct (.matching 1 2 4 5 3 7)))) (.leaf (.direct (.matching 1 2 4 5 0 7)))) (.leaf (.direct (.matching 1 2 4 5 3 6)))) (.leaf (.direct (.matching 1 2 4 5 0 6))))) (.fork 15 (.fork 19 (.fork 21 (.fork 25 (.fork 27 (.leaf (.renumber [1,2,3,5,0,4,6,7])) (.leaf (.direct (.matching 1 2 3 5 6 7)))) (.leaf (.direct (.matching 1 2 3 5 4 7)))) (.leaf (.direct (.matching 1 2 3 5 0 7)))) (.leaf (.direct (.matching 1 2 3 5 4 6)))) (.leaf (.direct (.matching 1 2 3 5 0 6))))) (.fork 18 (.fork 19 (.fork 24 (.fork 25 (.fork 27 (.leaf (.renumber [1,2,0,5,3,4,6,7])) (.leaf (.direct (.matching 1 2 0 5 6 7)))) (.leaf (.direct (.matching 1 2 0 5 4 7)))) (.leaf (.direct (.matching 1 2 0 5 3 7)))) (.leaf (.direct (.matching 1 2 0 5 4 6)))) (.leaf (.direct (.matching 1 2 0 5 3 6)))))

private def prepare8 : Setup :=
  (.fork 10 (.fork 15 (.fork 20 (.fork 21 (.fork 26 (.fork 27 (.leaf (.renumber [1,2,3,4,0,5,6,7])) (.leaf (.direct (.matching 1 2 3 4 6 7)))) (.leaf (.direct (.matching 1 2 3 4 5 7)))) (.leaf (.direct (.matching 1 2 3 4 0 7)))) (.leaf (.direct (.matching 1 2 3 4 5 6)))) (.leaf (.direct (.matching 1 2 3 4 0 6)))) (.leaf (.direct (.matching 1 2 3 4 0 5))))

private def prepare9 : Setup :=
  (.fork 18 (.fork 20 (.fork 24 (.fork 26 (.fork 27 (.leaf (.renumber [1,2,0,4,3,5,6,7])) (.leaf (.direct (.matching 1 2 0 4 6 7)))) (.leaf (.direct (.matching 1 2 0 4 5 7)))) (.leaf (.direct (.matching 1 2 0 4 3 7)))) (.leaf (.direct (.matching 1 2 0 4 5 6)))) (.leaf (.direct (.matching 1 2 0 4 3 6))))

private def prepare10 : Setup :=
  (.fork 20 (.fork 25 (.fork 26 (.fork 27 (.leaf (.renumber [1,2,0,3,4,5,6,7])) (.leaf (.direct (.matching 1 2 0 3 6 7)))) (.leaf (.direct (.matching 1 2 0 3 5 7)))) (.leaf (.direct (.matching 1 2 0 3 4 7)))) (.leaf (.direct (.matching 1 2 0 3 5 6))))

private def prepare11 : Setup :=
  (.fork 13 (.fork 14 (.fork 16 (.fork 18 (.fork 19 (.fork 20 (.fork 22 (.fork 24 (.fork 25 (.fork 26 (.fork 27 (.leaf (.direct (.cover 0 2))) (.leaf (.renumber [0,2,6,7,1,3,4,5]))) (.leaf (.renumber [0,2,5,7,1,3,4,6]))) (.leaf (.renumber [0,2,4,7,1,3,5,6]))) (.leaf (.renumber [0,2,3,7,1,4,5,6]))) (.leaf (.renumber [0,2,1,7,3,4,5,6]))) (.fork 22 (.fork 24 (.fork 25 (.leaf (.renumber [0,2,5,6,1,3,4,7])) (.leaf (.direct (.matching 0 2 5 6 4 7)))) (.leaf (.direct (.matching 0 2 5 6 3 7)))) (.leaf (.direct (.matching 0 2 5 6 1 7))))) (.fork 22 (.fork 24 (.fork 26 (.leaf (.renumber [0,2,4,6,1,3,5,7])) (.leaf (.direct (.matching 0 2 4 6 5 7)))) (.leaf (.direct (.matching 0 2 4 6 3 7)))) (.leaf (.direct (.matching 0 2 4 6 1 7))))) (.fork 22 (.fork 25 (.fork 26 (.leaf (.renumber [0,2,3,6,1,4,5,7])) (.leaf (.direct (.matching 0 2 3 6 5 7)))) (.leaf (.direct (.matching 0 2 3 6 4 7)))) (.leaf (.direct (.matching 0 2 3 6 1 7))))) (.fork 24 (.fork 25 (.fork 26 (.leaf (.renumber [0,2,1,6,3,4,5,7])) (.leaf (.direct (.matching 0 2 1 6 5 7)))) (.leaf (.direct (.matching 0 2 1 6 4 7)))) (.leaf (.direct (.matching 0 2 1 6 3 7))))) (.fork 16 (.fork 18 (.fork 22 (.fork 24 (.fork 27 (.leaf (.renumber [0,2,4,5,1,3,6,7])) (.leaf (.direct (.matching 0 2 4 5 6 7)))) (.leaf (.direct (.matching 0 2 4 5 3 7)))) (.leaf (.direct (.matching 0 2 4 5 1 7)))) (.leaf (.direct (.matching 0 2 4 5 3 6)))) (.leaf (.direct (.matching 0 2 4 5 1 6))))) (.fork 16 (.fork 19 (.fork 22 (.fork 25 (.fork 27 (.leaf (.renumber [0,2,3,5,1,4,6,7])) (.leaf (.direct (.matching 0 2 3 5 6 7)))) (.leaf (.direct (.matching 0 2 3 5 4 7)))) (.leaf (.direct (.matching 0 2 3 5 1 7)))) (.leaf (.direct (.matching 0 2 3 5 4 6)))) (.leaf (.direct (.matching 0 2 3 5 1 6)))))

private def prepare12 : Setup :=
  (.fork 18 (.fork 19 (.fork 24 (.fork 25 (.fork 27 (.leaf (.renumber [0,2,1,5,3,4,6,7])) (.leaf (.direct (.matching 0 2 1 5 6 7)))) (.leaf (.direct (.matching 0 2 1 5 4 7)))) (.leaf (.direct (.matching 0 2 1 5 3 7)))) (.leaf (.direct (.matching 0 2 1 5 4 6)))) (.leaf (.direct (.matching 0 2 1 5 3 6))))

private def prepare13 : Setup :=
  (.fork 16 (.fork 20 (.fork 22 (.fork 26 (.fork 27 (.leaf (.renumber [0,2,3,4,1,5,6,7])) (.leaf (.direct (.matching 0 2 3 4 6 7)))) (.leaf (.direct (.matching 0 2 3 4 5 7)))) (.leaf (.direct (.matching 0 2 3 4 1 7)))) (.leaf (.direct (.matching 0 2 3 4 5 6)))) (.leaf (.direct (.matching 0 2 3 4 1 6))))

private def prepare14 : Setup :=
  (.fork 20 (.fork 24 (.fork 26 (.fork 27 (.leaf (.renumber [0,2,1,4,3,5,6,7])) (.leaf (.direct (.matching 0 2 1 4 6 7)))) (.leaf (.direct (.matching 0 2 1 4 5 7)))) (.leaf (.direct (.matching 0 2 1 4 3 7)))) (.leaf (.direct (.matching 0 2 1 4 5 6))))

private def prepare15 : Setup :=
  (.fork 25 (.fork 26 (.fork 27 (.leaf (.renumber [0,2,1,3,4,5,6,7])) (.leaf (.direct (.matching 0 2 1 3 6 7)))) (.leaf (.direct (.matching 0 2 1 3 5 7)))) (.leaf (.direct (.matching 0 2 1 3 4 7))))

private def prepare16 : Setup :=
  (.fork 14 (.fork 17 (.fork 18 (.fork 19 (.fork 20 (.fork 23 (.fork 24 (.fork 25 (.fork 26 (.fork 27 (.leaf (.direct (.cover 0 1))) (.leaf (.renumber [0,1,6,7,2,3,4,5]))) (.leaf (.renumber [0,1,5,7,2,3,4,6]))) (.leaf (.renumber [0,1,4,7,2,3,5,6]))) (.leaf (.renumber [0,1,3,7,2,4,5,6]))) (.leaf (.renumber [0,1,2,7,3,4,5,6]))) (.fork 23 (.fork 24 (.fork 25 (.leaf (.renumber [0,1,5,6,2,3,4,7])) (.leaf (.direct (.matching 0 1 5 6 4 7)))) (.leaf (.direct (.matching 0 1 5 6 3 7)))) (.leaf (.direct (.matching 0 1 5 6 2 7))))) (.fork 23 (.fork 24 (.fork 26 (.leaf (.renumber [0,1,4,6,2,3,5,7])) (.leaf (.direct (.matching 0 1 4 6 5 7)))) (.leaf (.direct (.matching 0 1 4 6 3 7)))) (.leaf (.direct (.matching 0 1 4 6 2 7))))) (.fork 23 (.fork 25 (.fork 26 (.leaf (.renumber [0,1,3,6,2,4,5,7])) (.leaf (.direct (.matching 0 1 3 6 5 7)))) (.leaf (.direct (.matching 0 1 3 6 4 7)))) (.leaf (.direct (.matching 0 1 3 6 2 7))))) (.fork 24 (.fork 25 (.fork 26 (.leaf (.renumber [0,1,2,6,3,4,5,7])) (.leaf (.direct (.matching 0 1 2 6 5 7)))) (.leaf (.direct (.matching 0 1 2 6 4 7)))) (.leaf (.direct (.matching 0 1 2 6 3 7))))) (.fork 17 (.fork 18 (.fork 23 (.fork 24 (.fork 27 (.leaf (.renumber [0,1,4,5,2,3,6,7])) (.leaf (.direct (.matching 0 1 4 5 6 7)))) (.leaf (.direct (.matching 0 1 4 5 3 7)))) (.leaf (.direct (.matching 0 1 4 5 2 7)))) (.leaf (.direct (.matching 0 1 4 5 3 6)))) (.leaf (.direct (.matching 0 1 4 5 2 6)))))

private def prepare17 : Setup :=
  (.fork 17 (.fork 19 (.fork 23 (.fork 25 (.fork 27 (.leaf (.renumber [0,1,3,5,2,4,6,7])) (.leaf (.direct (.matching 0 1 3 5 6 7)))) (.leaf (.direct (.matching 0 1 3 5 4 7)))) (.leaf (.direct (.matching 0 1 3 5 2 7)))) (.leaf (.direct (.matching 0 1 3 5 4 6)))) (.leaf (.direct (.matching 0 1 3 5 2 6))))

private def prepare18 : Setup :=
  (.fork 19 (.fork 24 (.fork 25 (.fork 27 (.leaf (.renumber [0,1,2,5,3,4,6,7])) (.leaf (.direct (.matching 0 1 2 5 6 7)))) (.leaf (.direct (.matching 0 1 2 5 4 7)))) (.leaf (.direct (.matching 0 1 2 5 3 7)))) (.leaf (.direct (.matching 0 1 2 5 4 6))))

private def prepare19 : Setup :=
  (.fork 20 (.fork 23 (.fork 26 (.fork 27 (.leaf (.renumber [0,1,3,4,2,5,6,7])) (.leaf (.direct (.matching 0 1 3 4 6 7)))) (.leaf (.direct (.matching 0 1 3 4 5 7)))) (.leaf (.direct (.matching 0 1 3 4 2 7)))) (.leaf (.direct (.matching 0 1 3 4 5 6))))

private def prepare20 : Setup :=
  (.fork 24 (.fork 26 (.fork 27 (.leaf (.renumber [0,1,2,4,3,5,6,7])) (.leaf (.direct (.matching 0 1 2 4 6 7)))) (.leaf (.direct (.matching 0 1 2 4 5 7)))) (.leaf (.direct (.matching 0 1 2 4 3 7))))

private def prepare21 : Setup :=
  (.fork 26 (.fork 27 (.leaf (.renumber [0,1,2,3,4,5,6,7])) (.leaf (.direct (.matching 0 1 2 3 6 7)))) (.leaf (.direct (.matching 0 1 2 3 5 7))))

def allGraphs : Setup := (.fork 0 (.fork 1 (.fork 2 (.fork 3 (.fork 4 (.fork 5 prepare0 prepare1) (.fork 6 prepare2 prepare3)) (.fork 7 (.fork 8 prepare4 prepare5) (.fork 12 prepare6 (.leaf (.direct (.matching 0 3 1 4 2 5)))))) (.fork 3 (.fork 6 (.fork 9 prepare7 prepare8) (.fork 13 prepare9 (.leaf (.direct (.matching 1 2 0 4 3 5))))) (.fork 14 (.fork 19 prepare10 (.leaf (.direct (.matching 1 2 0 3 4 6)))) (.leaf (.direct (.matching 1 2 0 3 4 5)))))) (.fork 4 (.fork 7 (.fork 9 (.fork 11 prepare11 prepare12) (.fork 11 prepare13 (.leaf (.direct (.matching 0 2 3 4 1 5))))) (.fork 13 (.fork 18 prepare14 (.leaf (.direct (.matching 0 2 1 4 3 6)))) (.leaf (.direct (.matching 0 2 1 4 3 5))))) (.fork 14 (.fork 19 (.fork 20 prepare15 (.leaf (.direct (.matching 0 2 1 3 5 6)))) (.leaf (.direct (.matching 0 2 1 3 4 6)))) (.leaf (.direct (.matching 0 2 1 3 4 5)))))) (.fork 5 (.fork 8 (.fork 9 (.fork 12 (.fork 13 prepare16 prepare17) (.fork 18 prepare18 (.leaf (.direct (.matching 0 1 2 5 3 6))))) (.fork 12 (.fork 17 prepare19 (.leaf (.direct (.matching 0 1 3 4 2 6)))) (.leaf (.direct (.matching 0 1 3 4 2 5))))) (.fork 13 (.fork 18 (.fork 20 prepare20 (.leaf (.direct (.matching 0 1 2 4 5 6)))) (.leaf (.direct (.matching 0 1 2 4 3 6)))) (.leaf (.direct (.matching 0 1 2 4 3 5))))) (.fork 14 (.fork 19 (.fork 20 (.fork 25 prepare21 (.leaf (.direct (.matching 0 1 2 3 4 7)))) (.leaf (.direct (.matching 0 1 2 3 5 6)))) (.leaf (.direct (.matching 0 1 2 3 4 6)))) (.leaf (.direct (.matching 0 1 2 3 4 5))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem universal_pass : allGraphs.check []=true := by decide +kernel

/-- Every one of the 2^28 graphs has a witnessed outcome, possibly after
renumbering its vertices. The permutation and the outcome are both checked. -/
theorem all_eight_graphs (g : Nat → Bool) :
    (∃ w : Outcome, w.valid=true ∧ Holds g w.required) ∨
    ∃ order : List Nat, ValidOrder order=true ∧
      ∃ w : Outcome, w.valid=true ∧ Holds (relabel g order) w.required := by
  obtain ⟨target,valid,known⟩ := allGraphs.sound g [] universal_pass (by simp [Holds])
  cases target with
  | direct w => exact Or.inl ⟨w,valid,known⟩
  | renumber order =>
    refine Or.inr ⟨order,valid,normalized_eight_graph_classification _ ?_⟩
    intro p hp
    exact known _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

end Erdos19.EightGraph
end

/- Source module EightGraphMeaning -/
section
namespace Erdos19.EightGraph

abbrev Vertex := Fin 8
abbrev Graph := Nat → Bool

inductive Shape where
  | six | matching | triangle | four | wheel

def tier : Shape → Vertex → Fin 5
  | .matching,i => ⟨([0,0,1,1,2,2,3,4][i.val]!).mod 5, Nat.mod_lt _ (by decide)⟩
  | .triangle,i => ⟨([0,0,0,1,1,2,3,4][i.val]!).mod 5, Nat.mod_lt _ (by decide)⟩
  | .four,i => ⟨([0,0,0,0,1,2,3,4][i.val]!).mod 5, Nat.mod_lt _ (by decide)⟩
  | _,_ => 0

def diagonal (i j : Vertex) : Bool :=
  [(0,2),(0,3),(1,3),(1,4),(2,4)].contains (min i.val j.val,max i.val j.val)

/-- The bit at a pair is specified only when the canonical shape needs it.
True is physical disjointness. The wheel uses geometric rim order. -/
def needed (s : Shape) (i j : Vertex) : Option Bool :=
  if i=j then none else match s with
  | .six => if i.val<6 ∧ j.val<6 then some false else none
  | .wheel => some (diagonal i j)
  | t => if tier t i=tier t j then some true else none

def shape : Outcome → Shape
  | .cover .. => .six
  | .matching .. => .matching
  | .triangleEdge .. => .triangle
  | .four .. => .four
  | .cycle .. => .wheel

def ordering (w : Outcome) : List Nat :=
  let other := (List.range 8).filter fun n => !w.vertices.contains n
  match w with
  | .cover a b => other++[a,b]
  | .cycle a b c d e => [a,c,e,b,d]++other
  | _ => w.vertices++other

def vertex (n : Nat) : Vertex := ⟨n%8,Nat.mod_lt _ (by decide)⟩
def atRow (o : List Nat) (i : Vertex) : Vertex := vertex (o[i.val]!)
def inverseRow (o : List Nat) (j : Vertex) : Vertex := vertex (o.idxOf j.val)

private def every (f : Vertex → Bool) := (List.finRange 8).all f

private theorem each {f : Vertex → Bool} (h : every f=true) (i : Vertex) : f i=true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

def inverseCheck (o : List Nat) := every fun i =>
  decide (inverseRow o (atRow o i)=i ∧ atRow o (inverseRow o i)=i)

def mapped (o : List Nat) (i j : Vertex) := edge (atRow o i).val (atRow o j).val

def semanticCheck (w : Outcome) : Bool :=
  inverseCheck (ordering w) && every (fun i => every fun j =>
    match needed (shape w) i j with
    | none => true
    | some b => w.required.contains (mapped (ordering w) i j,b))

def permutationCheck (o : List Nat) : Bool :=
  inverseCheck o && every (fun i => every fun j =>
    if i=j then true else decide (originalEdge o (edge i.val j.val)=mapped o i j))

/-- Both inverse identities are retained to transport colorings and lines. -/
structure Order where
  f : Vertex → Vertex
  inv : Vertex → Vertex
  left : ∀ i, inv (f i)=i
  right : ∀ i, f (inv i)=i

def orderOf (o : List Nat) (pass : inverseCheck o=true) : Order where
  f := atRow o
  inv := inverseRow o
  left i := (of_decide_eq_true (each pass i)).1
  right i := (of_decide_eq_true (each pass i)).2

def Order.thenOrder (b a : Order) : Order where
  f i := b.f (a.f i)
  inv i := a.inv (b.inv i)
  left i := by rw [b.left,a.left]
  right i := by rw [a.right,b.right]

def Realizes (g : Graph) (o : Order) (s : Shape) : Prop :=
  ∀ i j : Vertex,∀ b : Bool,needed s i j=some b → g (edge (o.f i).val (o.f j).val)=b

theorem real_of_checked {g : Graph} {w : Outcome}
    (verified : semanticCheck w=true) (known : Holds g w.required) :
    ∃ o : Order,Realizes g o (shape w) := by
  obtain ⟨inv,covered⟩:=Bool.and_eq_true_iff.mp verified
  refine ⟨orderOf (ordering w) inv,?_⟩
  intro i j b h
  have entry:=each (each covered i) j
  simp only [h] at entry
  exact known _ (List.contains_iff_mem.mp entry)

theorem real_of_renumbered {g : Graph} {o : List Nat} (verified : permutationCheck o=true)
    {s : Shape} {a : Order} (real : Realizes (relabel g o) a s) :
    ∃ result : Order,Realizes g result s := by
  obtain ⟨inv,numbered⟩:=Bool.and_eq_true_iff.mp verified
  refine ⟨(orderOf o inv).thenOrder a,?_⟩
  intro i j b h
  have ij : i≠j := by rintro rfl; simp [needed] at h
  have diff : a.f i≠a.f j := by
    intro same
    exact ij ((a.left i).symm.trans ((congrArg a.inv same).trans (a.left j)))
  have value:=each (each numbered (a.f i)) (a.f j)
  simp only [if_neg diff,decide_eq_true_eq] at value
  have source:=real i j b h
  unfold relabel at source
  rw [value] at source
  exact source

end Erdos19.EightGraph
end

/- Source module AllEightMeanings -/
section
namespace Erdos19.EightGraph

def Tree.allMeanings : Tree → Bool
  | .leaf w => semanticCheck w
  | .fork _ a b => a.allMeanings && b.allMeanings

def FirstStep.meaning : FirstStep → Bool
  | .direct w => semanticCheck w
  | .renumber o => permutationCheck o

def Setup.allMeanings : Setup → Bool
  | .leaf f => f.meaning
  | .fork _ a b => a.allMeanings && b.allMeanings

private theorem add_fact {g : Graph} {v : Bool} {k : Nat} {facts : List Literal}
    (known : Holds g facts) (bit : g k=v) : Holds g ((k,v)::facts) := by
  intro p hp
  rcases List.mem_cons.mp hp with h|h
  · subst p
    exact bit
  · exact known p h

theorem Tree.withMeaning (t : Tree) (g : Graph) (facts : List Literal)
    (pass : t.check facts=true) (meaning : t.allMeanings=true) (known : Holds g facts) :
    ∃ w : Outcome, semanticCheck w=true ∧ Holds g w.required := by
  induction t generalizing facts with
  | leaf w =>
    have covered:=(Bool.and_eq_true_iff.mp pass).2
    exact ⟨w,meaning,fun p hp =>
      known p (List.contains_iff_mem.mp (List.all_eq_true.mp covered p hp))⟩
  | fork k a b ha hb =>
    obtain ⟨pa,pb⟩:=Bool.and_eq_true_iff.mp pass
    obtain ⟨ma,mb⟩:=Bool.and_eq_true_iff.mp meaning
    cases bit : g k with
    | false => exact ha _ pa ma (add_fact known bit)
    | true => exact hb _ pb mb (add_fact known bit)

theorem Setup.withMeaning (t : Setup) (g : Graph) (facts : List Literal)
    (pass : t.check facts=true) (meaning : t.allMeanings=true) (known : Holds g facts) :
    ∃ f : FirstStep, f.meaning=true ∧ Holds g f.required := by
  induction t generalizing facts with
  | leaf w =>
    have covered:=(Bool.and_eq_true_iff.mp pass).2
    exact ⟨w,meaning,fun p hp =>
      known p (List.contains_iff_mem.mp (List.all_eq_true.mp covered p hp))⟩
  | fork k a b ha hb =>
    obtain ⟨pa,pb⟩:=Bool.and_eq_true_iff.mp pass
    obtain ⟨ma,mb⟩:=Bool.and_eq_true_iff.mp meaning
    cases bit : g k with
    | false => exact ha _ pa ma (add_fact known bit)
    | true => exact hb _ pb mb (add_fact known bit)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalized_explained : certificate.allMeanings=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem setup_explained : allGraphs.allMeanings=true := by decide +kernel

/-- On *every* assignment of the 28 edge bits, an actual two-sided
permutation puts the graph into one of the five geometric/coloring patterns. -/
theorem realized_eight_graph (g : Graph) : ∃ s : Shape,∃ p : Order,Realizes g p s := by
  obtain ⟨f,meaning,facts⟩:=allGraphs.withMeaning g [] universal_pass setup_explained (by simp [Holds])
  cases f with
  | direct w => exact ⟨shape w,real_of_checked meaning facts⟩
  | renumber o =>
    have norm : Holds (relabel g o) normalized := by
      intro p hp
      exact facts _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    obtain ⟨w,checked,holds⟩:=certificate.withMeaning _ _ normalized_pass normalized_explained norm
    obtain ⟨a,real⟩:=real_of_checked checked holds
    exact ⟨shape w,real_of_renumbered meaning real⟩

end Erdos19.EightGraph
end

/- Source module EightGraphGeometry -/
section
namespace Erdos19.EightGraph

variable {P : Type*} [DecidableEq P]

private def ends (k : Nat) : Vertex × Vertex :=
  let p:=(pairs[k]?).getD (0,0)
  (vertex p.1,vertex p.2)

private theorem ends_of_pair : ∀ i j : Vertex,i≠j →
    ends (edge i.val j.val)=(i,j) ∨ ends (edge i.val j.val)=(j,i) := by decide +kernel

def physicalBits (rows : Vertex → Finset P) (k : Nat) : Bool :=
  decide (Disjoint (rows (ends k).1) (rows (ends k).2))

theorem physical_bit (rows : Vertex → Finset P) {i j : Vertex} (diff : i≠j) :
    physicalBits rows (edge i.val j.val)=decide (Disjoint (rows i) (rows j)) := by
  rcases ends_of_pair i j diff with h|h
  · simp [physicalBits,h]
  · simp [physicalBits,h,disjoint_comm]

theorem Order.injective (a : Order) : Function.Injective a.f := by
  intro i j eq
  exact (a.left i).symm.trans ((congrArg a.inv eq).trans (a.left j))

def Order.equiv (a : Order) : Vertex ≃ Vertex where
  toFun := a.f
  invFun := a.inv
  left_inv := a.left
  right_inv := a.right

def FiveColorable (rows : Vertex → Finset P) : Prop :=
  ∃ color : Vertex → Fin 5,∀ i j : Vertex,i≠j →
    (rows i∩rows j).Nonempty → color i≠color j

theorem forced_disjoint {rows : Vertex → Finset P} {a : Order} {s : Shape}
    (real : Realizes (physicalBits rows) a s) (i j : Vertex)
    (h : needed s i j=some true) : Disjoint (rows (a.f i)) (rows (a.f j)) := by
  have ij : i≠j := by rintro rfl; simp [needed] at h
  have v:=real i j true h
  rw [physical_bit rows (fun eq => ij (a.injective eq))] at v
  exact of_decide_eq_true v

theorem forced_meet {rows : Vertex → Finset P} {a : Order} {s : Shape}
    (real : Realizes (physicalBits rows) a s) (i j : Vertex)
    (h : needed s i j=some false) : (rows (a.f i)∩rows (a.f j)).Nonempty := by
  have ij : i≠j := by rintro rfl; simp [needed] at h
  have v:=real i j false h
  rw [physical_bit rows (fun eq => ij (a.injective eq))] at v
  by_contra empty
  have dis : Disjoint (rows (a.f i)) (rows (a.f j)) :=
    Finset.disjoint_left.mpr (fun _ irow jrow => empty ⟨_,Finset.mem_inter.mpr ⟨irow,jrow⟩⟩)
  simp [dis] at v

/-- Pull the canonical five colors back by the explicit inverse permutation. -/
theorem five_of_tiers {rows : Vertex → Finset P} {a : Order} {s : Shape}
    (real : Realizes (physicalBits rows) a s)
    (same : ∀ i j : Vertex,i≠j → tier s i=tier s j → needed s i j=some true) :
    FiveColorable rows := by
  refine ⟨fun i => tier s (a.inv i),?_⟩
  intro i j ij meet equality
  have diff : a.inv i≠a.inv j := by
    intro eq
    exact ij ((a.right i).symm.trans ((congrArg a.f eq).trans (a.right j)))
  have dis:=forced_disjoint real (a.inv i) (a.inv j) (same _ _ diff equality)
  rw [a.right,a.right] at dis
  obtain ⟨v,hv⟩:=meet
  exact Finset.disjoint_left.mp dis (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

theorem six_of_shape {rows : Vertex → Finset P} {a : Order}
    (real : Realizes (physicalBits rows) a .six) {i j : Vertex}
    (hi : i.val<6) (hj : j.val<6) (diff : i≠j) :
    (rows (a.f i)∩rows (a.f j)).Nonempty :=
  forced_meet real i j (by simp [needed,diff,hi,hj])

theorem five_of_matching {rows : Vertex → Finset P} {a : Order}
    (h : Realizes (physicalBits rows) a .matching) : FiveColorable rows :=
  five_of_tiers h (by intro i j ne same; simp [needed,ne,same])

theorem five_of_triangle {rows : Vertex → Finset P} {a : Order}
    (h : Realizes (physicalBits rows) a .triangle) : FiveColorable rows :=
  five_of_tiers h (by intro i j ne same; simp [needed,ne,same])

theorem five_of_four {rows : Vertex → Finset P} {a : Order}
    (h : Realizes (physicalBits rows) a .four) : FiveColorable rows :=
  five_of_tiers h (by intro i j ne same; simp [needed,ne,same])

end Erdos19.EightGraph
end

/- Source module WheelSupport -/
section
namespace Erdos19.EightLines

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

private theorem two_mem {s : Finset V} {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (ab : a ≠ b) : 2 ≤ s.card := by
  have sub : ({a,b} : Finset V) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h|h <;> subst x <;> assumption
  simpa [ab] using Finset.card_le_card sub

private theorem three_mem {s : Finset V} {a b c : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 3 ≤ s.card := by
  have sub : ({a,b,c} : Finset V) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h|h|h <;> subst x <;> assumption
  simpa [ab,ac,bc] using Finset.card_le_card sub

/-- Even if nonneighbors of the cycle have coincident representatives, the
five consecutive inequalities force at least three distinct points. -/
private theorem odd_witnesses {s : Finset V} {a b c d e : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (he : e ∈ s)
    (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (de : d ≠ e) (ea : e ≠ a) :
    3 ≤ s.card := by
  by_contra small
  have dich (x : V) (hx : x ∈ s) : x=a ∨ x=b := by
    by_cases hxa : x=a
    · exact Or.inl hxa
    by_cases hxb : x=b
    · exact Or.inr hxb
    have impossible := three_mem ha hb hx ab hxa.symm hxb.symm
    omega
  have ca : c=a := (dich c hc).resolve_right bc.symm
  have db : d=b := (dich d hd).resolve_left (fun da => cd (ca.trans da.symm))
  exact ea ((dich e he).resolve_right (fun eb => de (db.trans eb.symm)))

/-- Five ordered rim lines. Consecutive lines intersect and all diagonals
are disjoint. An outside line meeting the rim need not meet it only once. -/
structure Rim (V : Type*) [DecidableEq V] where
  a : Finset V
  b : Finset V
  c : Finset V
  d : Finset V
  e : Finset V
  ab : (a ∩ b).Nonempty
  bc : (b ∩ c).Nonempty
  cd : (c ∩ d).Nonempty
  de : (d ∩ e).Nonempty
  ea : (e ∩ a).Nonempty
  ac : Disjoint a c
  ce : Disjoint c e
  eb : Disjoint e b
  bd : Disjoint b d
  da : Disjoint d a

def Rim.support (R : Rim V) := R.a ∪ R.b ∪ R.c ∪ R.d ∪ R.e

def Rim.incidences (R : Rim V) := R.a.card+R.b.card+R.c.card+R.d.card+R.e.card

def Rim.Meets (R : Rim V) (h : Finset V) : Prop :=
  (h ∩ R.a).Nonempty ∧ (h ∩ R.b).Nonempty ∧ (h ∩ R.c).Nonempty ∧
  (h ∩ R.d).Nonempty ∧ (h ∩ R.e).Nonempty

private theorem union_save (s t : Finset V) {k : ℕ} (h : k ≤ (s ∩ t).card) :
    (s ∪ t).card+k ≤ s.card+t.card := by
  have identity := Finset.card_union_add_card_inter s t
  omega

theorem Rim.support_bound (R : Rim V) : R.support.card+5 ≤ R.incidences := by
  obtain ⟨y,hy⟩:=R.bc
  obtain ⟨z,hz⟩:=R.cd
  obtain ⟨t,ht⟩:=R.de
  obtain ⟨u,hu⟩:=R.ea
  rcases Finset.mem_inter.mp hy with ⟨yb,yc⟩
  rcases Finset.mem_inter.mp hz with ⟨zc,zd⟩
  rcases Finset.mem_inter.mp ht with ⟨td,te⟩
  rcases Finset.mem_inter.mp hu with ⟨ue,ua⟩
  have first := union_save R.a R.b (k:=1) (Finset.card_pos.mpr R.ab)
  have second := union_save (R.a∪R.b) R.c (k:=1) (Finset.card_pos.mpr
    ⟨y,Finset.mem_inter.mpr ⟨Finset.mem_union_right _ yb,yc⟩⟩)
  have third := union_save (R.a∪R.b∪R.c) R.d (k:=1) (Finset.card_pos.mpr
    ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_union_right _ zc,zd⟩⟩)
  have diff : t ≠ u := by
    rintro rfl
    exact (Finset.disjoint_left.mp R.da) td ua
  have tlast : t ∈ (R.a∪R.b∪R.c∪R.d)∩R.e :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ td,te⟩
  have ulast : u ∈ (R.a∪R.b∪R.c∪R.d)∩R.e := by
    simp only [Finset.mem_inter,Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl ua)),ue⟩
  have last := union_save (R.a∪R.b∪R.c∪R.d) R.e (two_mem tlast ulast diff)
  unfold Rim.support Rim.incidences
  omega

theorem Rim.hub_overlap (R : Rim V) (h : Finset V) (meets : R.Meets h) :
    3 ≤ (R.support ∩ h).card := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩:=meets
  rcases Finset.mem_inter.mp ha with ⟨ah,aa⟩
  rcases Finset.mem_inter.mp hb with ⟨bh,bb⟩
  rcases Finset.mem_inter.mp hc with ⟨ch,cc⟩
  rcases Finset.mem_inter.mp hd with ⟨dh,dd⟩
  rcases Finset.mem_inter.mp he with ⟨eh,ee⟩
  have sa : a ∈ R.support ∩ h := by simp [Rim.support,ah,aa]
  have sb : b ∈ R.support ∩ h := by simp [Rim.support,bh,bb]
  have sc : c ∈ R.support ∩ h := by simp [Rim.support,ch,cc]
  have sd : d ∈ R.support ∩ h := by simp [Rim.support,dh,dd]
  have se : e ∈ R.support ∩ h := by simp [Rim.support,eh,ee]
  apply odd_witnesses sa sc se sb sd
  · rintro rfl
    exact (Finset.disjoint_left.mp R.ac) aa cc
  · rintro rfl
    exact (Finset.disjoint_left.mp R.ce) cc ee
  · rintro rfl
    exact (Finset.disjoint_left.mp R.eb) ee bb
  · rintro rfl
    exact (Finset.disjoint_left.mp R.bd) bb dd
  · rintro rfl
    exact (Finset.disjoint_left.mp R.da) dd aa

/-- The entire union has at most twelve points under the 26-incidence bound
forced by the Erdős 19 pair budget for eight large lines. -/
theorem wheel_support_at_most_twelve (R : Rim V) (h i j : Finset V)
    (hh : R.Meets h) (hi : R.Meets i) (hj : R.Meets j)
    (budget : R.incidences+h.card+i.card+j.card ≤ 26) :
    (R.support∪h∪i∪j).card ≤ 12 := by
  have rim := R.support_bound
  have first := union_save R.support h (R.hub_overlap h hh)
  have second := union_save (R.support∪h) i (k:=3) (by
    apply (R.hub_overlap i hi).trans (Finset.card_le_card ?_)
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨xa,xb⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ xa,xb⟩)
  have third := union_save (R.support∪h∪i) j (k:=3) (by
    apply (R.hub_overlap j hj).trans (Finset.card_le_card ?_)
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨xa,xb⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ xa),xb⟩)
  omega

/-- The exact pair loss forces the incidence bound for eight large lines. -/
theorem eight_line_incidence_budget (S : Finset (Finset V)) (eight : S.card=8)
    (sizes : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5)
    (loss : (∑ b ∈ S, b.card.choose 2 - 1) ≤ 23) : (∑ b ∈ S, b.card) ≤ 26 := by
  have single (b : Finset V) (hb : b ∈ S) : 3*b.card ≤ (b.card.choose 2 - 1)+7 := by
    obtain ⟨lo,hi⟩ := sizes b hb
    have choices : b.card=3 ∨ b.card=4 ∨ b.card=5 := by omega
    rcases choices with h|h|h <;> rw [h] <;> decide
  have total : 3 * (∑ b ∈ S, b.card) ≤ (∑ b ∈ S, b.card.choose 2 - 1)+56 := by
    calc
      _ = ∑ b ∈ S, 3*b.card := Finset.mul_sum ..
      _ ≤ ∑ b ∈ S, ((b.card.choose 2 - 1)+7) := Finset.sum_le_sum single
      _ = _ := by simp [Finset.sum_add_distrib,eight]
  omega


end Erdos19.EightLines
end

/- Source module EightPhysicalWheel -/
section
namespace Erdos19.EightGraph
open scoped BigOperators
open Erdos19.EightLines

variable {P : Type*} [DecidableEq P]

def unionOf (rows : Vertex → Finset P) := (Finset.univ : Finset Vertex).biUnion rows

private theorem reordered_union (rows : Vertex → Finset P) (a : Order) :
    unionOf (fun i => rows (a.f i))=unionOf rows := by
  ext x
  simp only [unionOf,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨a.f i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨a.inv i,by simpa only [a.right] using hi⟩

private theorem union_eight (r : Vertex → Finset P) :
    unionOf r=r 0∪r 1∪r 2∪r 3∪r 4∪r 5∪r 6∪r 7 := by
  ext x
  simp only [unionOf,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto
  · rintro ((((((h|h)|h)|h)|h)|h)|h)|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩

private theorem sum_eight (r : Vertex → Nat) :
    r 0+r 1+r 2+r 3+r 4+r 5+r 6+r 7=∑ i : Vertex,r i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ac_rfl

/-- The exceptional witness is in geometric rim order. Its five consecutive
intersections, five disjoint diagonals and fifteen hub-rim intersections
are direct consequences of the checked 28-bit graph representation. -/
theorem support_of_wheel {rows : Vertex → Finset P} {a : Order}
    (real : Realizes (physicalBits rows) a .wheel)
    (budget : (∑ i : Vertex,(rows i).card)≤26) : (unionOf rows).card≤12 := by
  let r :=fun i : Vertex => rows (a.f i)
  let R : Rim P :=
    { a:=r 0,b:=r 1,c:=r 2,d:=r 3,e:=r 4
      ab:=forced_meet real 0 1 (by decide)
      bc:=forced_meet real 1 2 (by decide)
      cd:=forced_meet real 2 3 (by decide)
      de:=forced_meet real 3 4 (by decide)
      ea:=forced_meet real 4 0 (by decide)
      ac:=forced_disjoint real 0 2 (by decide)
      ce:=forced_disjoint real 2 4 (by decide)
      eb:=forced_disjoint real 4 1 (by decide)
      bd:=forced_disjoint real 1 3 (by decide)
      da:=forced_disjoint real 3 0 (by decide) }
  have meet5 : R.Meets (r 5) :=
    ⟨forced_meet real 5 0 (by decide),forced_meet real 5 1 (by decide),
     forced_meet real 5 2 (by decide),forced_meet real 5 3 (by decide),forced_meet real 5 4 (by decide)⟩
  have meet6 : R.Meets (r 6) :=
    ⟨forced_meet real 6 0 (by decide),forced_meet real 6 1 (by decide),
     forced_meet real 6 2 (by decide),forced_meet real 6 3 (by decide),forced_meet real 6 4 (by decide)⟩
  have meet7 : R.Meets (r 7) :=
    ⟨forced_meet real 7 0 (by decide),forced_meet real 7 1 (by decide),
     forced_meet real 7 2 (by decide),forced_meet real 7 3 (by decide),forced_meet real 7 4 (by decide)⟩
  have total : R.incidences+(r 5).card+(r 6).card+(r 7).card≤26 := by
    change (r 0).card+(r 1).card+(r 2).card+(r 3).card+(r 4).card+(r 5).card+(r 6).card+(r 7).card≤26
    rw [sum_eight (fun i => (r i).card)]
    exact (Equiv.sum_comp a.equiv (fun j => (rows j).card)).le.trans budget
  have cap:=wheel_support_at_most_twelve R (r 5) (r 6) (r 7) meet5 meet6 meet7 total
  rw [←reordered_union rows a,union_eight]
  exact cap

end Erdos19.EightGraph
end

/- Source module ExactPartition -/
section
/- Choose the first uncovered incidence pair and one admissible block
containing it. This search reaches every unordered exact cover. -/
namespace E19Seven

def rest (cells : Nat → List Nat) (r : Nat) (qs : List Nat) :=
  qs.filter (fun p => decide (p ∉ cells r))

theorem in_rest (cells : Nat → List Nat) (r p : Nat) (qs : List Nat) :
    p∈rest cells r qs ↔ p∈qs ∧ p∉cells r := by simp [rest]

def eligible (cells : Nat → List Nat) (q r : Nat) (qs : List Nat) : Bool :=
  decide (q∈cells r) && (cells r).all (fun p => decide (p∈qs))

def partitions (choices : List Nat) (cells : Nat → List Nat) :
    Nat → List Nat → List (List Nat)
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _+1, [] => [[]]
  | n+1, q :: qs =>
    choices.flatMap fun r =>
      if eligible cells q r (q::qs) then
        (partitions choices cells n (rest cells r (q::qs))).map (r :: ·)
      else []

structure Covers (choices : List Nat) (cells : Nat → List Nat)
    (qs rows : List Nat) : Prop where
  nodup : rows.Nodup
  allowed : ∀ r∈rows,r∈choices
  nonempty : ∀ r∈rows,∃ p,p∈cells r
  inside : ∀ r∈rows,∀ p∈cells r,p∈qs
  covered : ∀ p∈qs,∃ r∈rows,p∈cells r
  unique : ∀ a∈rows,∀ b∈rows,∀ p,p∈cells a → p∈cells b → a=b

private theorem no_rows {choices cells qs rows} (ex : Covers choices cells qs rows)
    (empty : qs=[]) : rows=[] := by
  cases rows with
  | nil => rfl
  | cons r rs =>
    obtain ⟨p,h⟩ := ex.nonempty r (by simp)
    have bad := ex.inside r (by simp) p h
    rw [empty] at bad
    cases bad

private theorem remove_row {choices cells qs rows r} (ex : Covers choices cells qs rows)
    (hr : r∈rows) :
    Covers choices cells (rest cells r qs) (rows.erase r) := by
  refine ⟨ex.nodup.erase r,?_,?_,?_,?_,?_⟩
  · intro a ha
    exact ex.allowed a (List.mem_of_mem_erase ha)
  · intro a ha
    exact ex.nonempty a (List.mem_of_mem_erase ha)
  · intro a ha p hp
    have hra := List.mem_of_mem_erase ha
    apply (in_rest _ _ _ _).2
    refine ⟨ex.inside a hra p hp,?_⟩
    intro inR
    have eq := ex.unique a hra r hr p hp inR
    exact ex.nodup.not_mem_erase (eq ▸ ha)
  · intro p hp
    obtain ⟨pq,out⟩ := (in_rest _ _ _ _).1 hp
    obtain ⟨a,ha,pa⟩ := ex.covered p pq
    have ne : a≠r := fun eq => out (eq ▸ pa)
    exact ⟨a,(List.mem_erase_of_ne ne).2 ha,pa⟩
  · intro a ha b hb
    exact ex.unique a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)

theorem exact_partition_visited (choices : List Nat) (cells : Nat → List Nat)
    (fuel : Nat) (qs rows : List Nat) (room : rows.length≤fuel)
    (ex : Covers choices cells qs rows) :
    ∃ found∈partitions choices cells fuel qs, found.Perm rows := by
  induction fuel generalizing qs rows with
  | zero =>
    cases rows with
    | nil =>
      cases qs with
      | nil => exact ⟨[],by simp [partitions],List.Perm.refl _⟩
      | cons q qs =>
        obtain ⟨_,h,_⟩ := ex.covered q (by simp)
        cases h
    | cons r rows => simp at room
  | succ fuel ih =>
    cases qs with
    | nil =>
      have empty := no_rows ex rfl
      subst rows
      exact ⟨[],by simp [partitions],List.Perm.refl _⟩
    | cons q qs =>
      obtain ⟨r,hr,hit⟩ := ex.covered q (by simp)
      have eligibleRow : eligible cells q r (q::qs)=true := by
        simp [eligible,hit,List.all_eq_true]
        intro x hx
        exact List.mem_cons.mp (ex.inside r hr x hx)
      have len := List.length_erase_of_mem hr
      have smaller : (rows.erase r).length≤fuel := by omega
      obtain ⟨found,hfound,perm⟩ := ih (rest cells r (q::qs)) (rows.erase r) smaller (remove_row ex hr)
      refine ⟨r::found,?_,(perm.cons r).trans (List.perm_cons_erase hr).symm⟩
      apply List.mem_flatMap.mpr
      refine ⟨r,ex.allowed r hr,?_⟩
      rw [if_pos eligibleRow]
      exact List.mem_map.mpr ⟨found,hfound,rfl⟩

end E19Seven
end

/- Source module SevenEnumerate -/
section
namespace E19Seven

def linePairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun x => ((List.range 6).filter (x < ·)).map (x,·)

def geometricPairCells (mask : Nat) : List Nat :=
  (List.range 15).filter fun j =>
    let e := linePairs[j]!
    mask.testBit e.1 && mask.testBit e.2

def pairCells : Nat → List Nat
  | 3 => [0]
  | 5 => [1]
  | 6 => [5]
  | 7 => [0,1,5]
  | 9 => [2]
  | 10 => [6]
  | 11 => [0,2,6]
  | 12 => [9]
  | 13 => [1,2,9]
  | 14 => [5,6,9]
  | 15 => [0,1,2,5,6,9]
  | 17 => [3]
  | 18 => [7]
  | 19 => [0,3,7]
  | 20 => [10]
  | 21 => [1,3,10]
  | 22 => [5,7,10]
  | 23 => [0,1,3,5,7,10]
  | 24 => [12]
  | 25 => [2,3,12]
  | 26 => [6,7,12]
  | 27 => [0,2,3,6,7,12]
  | 28 => [9,10,12]
  | 29 => [1,2,3,9,10,12]
  | 30 => [5,6,7,9,10,12]
  | 31 => [0,1,2,3,5,6,7,9,10,12]
  | 33 => [4]
  | 34 => [8]
  | 35 => [0,4,8]
  | 36 => [11]
  | 37 => [1,4,11]
  | 38 => [5,8,11]
  | 39 => [0,1,4,5,8,11]
  | 40 => [13]
  | 41 => [2,4,13]
  | 42 => [6,8,13]
  | 43 => [0,2,4,6,8,13]
  | 44 => [9,11,13]
  | 45 => [1,2,4,9,11,13]
  | 46 => [5,6,8,9,11,13]
  | 47 => [0,1,2,4,5,6,8,9,11,13]
  | 48 => [14]
  | 49 => [3,4,14]
  | 50 => [7,8,14]
  | 51 => [0,3,4,7,8,14]
  | 52 => [10,11,14]
  | 53 => [1,3,4,10,11,14]
  | 54 => [5,7,8,10,11,14]
  | 55 => [0,1,3,4,5,7,8,10,11,14]
  | 56 => [12,13,14]
  | 57 => [2,3,4,12,13,14]
  | 58 => [6,7,8,12,13,14]
  | 59 => [0,2,3,4,6,7,8,12,13,14]
  | 60 => [9,10,11,12,13,14]
  | 61 => [1,2,3,4,9,10,11,12,13,14]
  | 62 => [5,6,7,8,9,10,11,12,13,14]
  | 63 => [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  | _ => []

theorem table_cells_geometric : ∀ m : Fin 64, pairCells m.val = geometricPairCells m.val := by decide +kernel

def highSites := (List.range 64).filter (fun m => !(pairCells m).isEmpty)
def cores := partitions highSites pairCells 13 (List.range 15)

def degreeAt (cores : List Nat) (i : Nat) := cores.countP (fun m => m.testBit i)

def privateChoices : List Nat → List (List Nat)
  | [] => [[]]
  | n::ns =>
    (List.range (6-n)).flatMap fun m =>
      if 3≤n+m then (privateChoices ns).map (m::·) else []

def siteChoices : List Nat → Nat → Nat → List (List Nat)
  | [],_,0 => [[]]
  | [],_,_+1 => []
  | _::_,_,0 => [[]]
  | m::ms,used,n+1 =>
    let take := if (used &&& m)==0 then (siteChoices ms (used ||| m) n).map (m::·) else []
    take ++ siteChoices ms used (n+1)

def cost (size : Nat) := size*(size-1)/2-1

def degrees (core : List Nat) := (List.range 6).map (degreeAt core)
def spentCost (core counts : List Nat) := ((List.zipWith (·+·) (degrees core) counts).map cost).sum
def baseSites (core counts : List Nat) :=
  core++(List.range 6).flatMap (fun i => List.replicate (counts[i]!) (2^i))
def options (core counts : List Nat) :=
  core++(List.range 6).filterMap (fun i => if 0<counts[i]! then some (2^i) else none)
def outside (core counts : List Nat) := 13-(baseSites core counts).length
def promoted (core counts selected : List Nat) :=
  let base := baseSites core counts
  let moved := selected.foldl (fun xs m => (64+m)::xs.erase m) base
  (moved++List.replicate (outside core counts) 64).mergeSort (· ≤ ·)

def classColumns (core counts : List Nat) : List (List Nat) :=
  if (baseSites core counts).length≤13 ∧ spentCost core counts+2≤23 then
    (List.range 6).flatMap fun n =>
      let b := n+outside core counts
      if 3≤b ∧ b≤5 ∧ spentCost core counts+cost b≤23 then
        (siteChoices (options core counts) 0 n).map (promoted core counts)
      else []
  else []

def sevenColumns :=
  cores.flatMap fun core =>
    ((privateChoices ((List.range 6).map (degreeAt core))).flatMap (classColumns core))

end E19Seven
end

/- Source module EightFiniteForms -/
section
namespace Erdos19.EightSearch

private def distinctAux : List Nat → List Nat → List Nat
  | [],_ => []
  | x::xs,seen =>
    if x∈seen then distinctAux xs seen else x::distinctAux xs (x::seen)

/-- Distinct occupied point types occur in first-occurrence order. -/
def oldTypes (before : List Nat) := distinctAux before []

private theorem mem_distinctAux (m : Nat) (xs seen : List Nat) :
    m∈distinctAux xs seen ↔ m∈xs ∧ m∉seen := by
  induction xs generalizing seen with
  | nil => simp [distinctAux]
  | cons x xs ih =>
    by_cases used : x∈seen <;> by_cases equal : m=x <;> simp_all [distinctAux,List.mem_cons]

private theorem nodup_distinctAux (xs seen : List Nat) : (distinctAux xs seen).Nodup := by
  induction xs generalizing seen with
  | nil => simp [distinctAux]
  | cons x xs ih =>
    by_cases used : x∈seen <;> simp [distinctAux,used,ih,mem_distinctAux]

theorem mem_oldTypes {m : Nat} {xs : List Nat} : m∈oldTypes xs ↔ m∈xs := by
  simp [oldTypes,mem_distinctAux]

theorem nodup_oldTypes (xs : List Nat) : (oldTypes xs).Nodup := nodup_distinctAux xs []

def markFirst (bit sig : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => if x=sig then (sig+bit)::xs else x::markFirst bit sig xs

def appendLine (bit : Nat) (last : Bool) (before : List Nat) (spent : Nat) :
    List (List Nat × Nat) :=
  (List.range 6).flatMap fun n =>
    (E19Seven.siteChoices (oldTypes before) 0 n).flatMap fun selected =>
      (List.range (6-n)).filterMap fun fresh =>
        let total := spent+E19Seven.cost (n+fresh)
        if 3≤n+fresh ∧ before.length+fresh≤13 ∧
            total+(if last then 0 else 2)≤23 ∧ (last=false ∨ before.length+fresh=13) then
          some (selected.foldl (fun xs m => markFirst bit m xs) before ++
            List.replicate fresh bit,total)
        else none

def eightForms (core counts : List Nat) : List (List Nat) :=
  let base:=E19Seven.baseSites core counts
  let spent:=E19Seven.spentCost core counts
  (appendLine 64 false base spent).flatMap fun s => (appendLine 128 true s.1 s.2).map Prod.fst

def unpackOrder (tag : Nat) : List Nat :=
  (List.range 8).map fun i => ((tag / 256) >>> (3*i)) % 8

def columnAt (ordered : List Nat) (p : Nat) : Nat :=
  ((List.range 8).map fun i => if ordered[i]!.testBit p then 2^i else 0).sum

def modelColumns (masks order : List Nat) : List Nat :=
  let relabelled:=order.map fun j => masks[j]!
  (List.range 13).map (columnAt relabelled)

def sortColumns (cols : List Nat) := cols.mergeSort (· ≤ ·)

def witnessOK (models : Array (List Nat)) (form : List Nat) (tag : Nat) : Bool :=
  match models[tag%256]? with
  | none => false
  | some masks =>
    let order:=unpackOrder tag
    decide (order.Perm (List.range 8)) &&
      (sortColumns (modelColumns masks order) == sortColumns form)

def witnessed (models : Array (List Nat)) : List (List Nat) → List Nat → Bool
  | [],[] => true
  | form::rest,tag::tail => witnessOK models form tag && witnessed models rest tail
  | _,_ => false

theorem witness_sound {models : Array (List Nat)} {form : List Nat} {tag : Nat}
    (pass : witnessOK models form tag=true) :
    ∃ masks order, models[tag%256]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm form := by
  cases h : models[tag%256]? with
  | none => simp [witnessOK,h] at pass
  | some masks =>
    have ok : (unpackOrder tag).Perm (List.range 8) ∧
        sortColumns (modelColumns masks (unpackOrder tag))=sortColumns form := by
      simpa only [witnessOK,h,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using pass
    refine ⟨masks,unpackOrder tag,(by first | exact h | rfl),ok.1,?_⟩
    have left := (List.mergeSort_perm (modelColumns masks (unpackOrder tag)) (· ≤ ·)).symm
    have right := List.mergeSort_perm form (· ≤ ·)
    change (modelColumns masks (unpackOrder tag)).Perm (sortColumns (modelColumns masks (unpackOrder tag))) at left
    rw [ok.2] at left
    exact left.trans right

theorem all_witnesses_sound (models : Array (List Nat)) (forms : List (List Nat)) (tags : List Nat)
    (pass : witnessed models forms tags=true) :
    ∀ form∈forms, ∃ tag∈tags, witnessOK models form tag=true := by
  induction forms generalizing tags with
  | nil => simp
  | cons f fs ih =>
    cases tags with
    | nil => simp [witnessed] at pass
    | cons t ts =>
      obtain ⟨hf,ht⟩:=Bool.and_eq_true_iff.mp pass
      intro form member
      rcases List.mem_cons.mp member with eq|inTail
      · subst form
        exact ⟨t,by simp,hf⟩
      · obtain ⟨a,ha,ok⟩:=ih ts ht form inTail
        exact ⟨a,List.mem_cons_of_mem _ ha,ok⟩

end Erdos19.EightSearch
end

/- Source module SevenInput -/
section
namespace E19Seven

inductive Fits : List Nat → List Nat → Prop
  | nil : Fits [] []
  | cons {n d ds ns} : 3≤n+d → n+d≤5 → Fits ns ds → Fits (n::ns) (d::ds)

theorem private_choices_complete {degrees counts : List Nat} (h : Fits degrees counts) :
    counts∈privateChoices degrees := by
  induction h with
  | nil => simp [privateChoices]
  | @cons n d ds ns lo hi _ ih =>
    apply List.mem_flatMap.mpr
    refine ⟨d,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos lo]
    exact List.mem_map.mpr ⟨ds,ih,rfl⟩

theorem site_choices_complete {allowed selected : List Nat} (used : Nat)
    (sub : selected.Sublist allowed)
    (safe : ∀ x∈selected, used &&& x = 0)
    (separate : selected.Pairwise (fun a b => a &&& b = 0)) :
    selected∈siteChoices allowed used selected.length := by
  induction sub generalizing used with
  | slnil => simp [siteChoices]
  | @cons ls rs a h ih =>
    cases ls with
    | nil => simp [siteChoices]
    | cons x xs =>
      apply List.mem_append.mpr
      exact Or.inr (ih used safe separate)
  | @cons_cons xs ys a h ih =>
    have zero := safe a (by simp)
    have sep := List.pairwise_cons.mp separate
    have newSafe (x : Nat) (hx : x∈xs) : (used ||| a) &&& x=0 := by
      rw [Nat.and_or_distrib_right,safe x (by simp [hx]),sep.1 x hx]
      rfl
    apply List.mem_append.mpr
    apply Or.inl
    have good : ((used &&& a)==0)=true := by simp [zero]
    rw [if_pos good]
    exact List.mem_map.mpr ⟨xs,ih (used ||| a) newSafe sep.2,rfl⟩

/-- Any valid choice of private-site counts and disjoint seventh-line sites
appears in the computed thirteen-column catalog for this labelled clique. -/
theorem plan_visited (core counts selected : List Nat)
    (hc : core∈cores) (fits : Fits (degrees core) counts)
    (sites : (baseSites core counts).length≤13)
    (costCap : spentCost core counts+2≤23)
    (select : selected.Sublist (options core counts))
    (dis : selected.Pairwise (fun a b => a &&& b=0))
    (lo : 3≤selected.length+outside core counts)
    (hi : selected.length+outside core counts≤5)
    (budget : spentCost core counts+cost (selected.length+outside core counts)≤23) :
    promoted core counts selected∈sevenColumns := by
  apply List.mem_flatMap.mpr
  refine ⟨core,hc,List.mem_flatMap.mpr ⟨counts,private_choices_complete fits,?_⟩⟩
  unfold classColumns
  rw [if_pos ⟨sites,costCap⟩]
  apply List.mem_flatMap.mpr
  refine ⟨selected.length,List.mem_range.mpr (by omega),?_⟩
  rw [if_pos ⟨lo,hi,budget⟩]
  apply List.mem_map.mpr
  exact ⟨selected,site_choices_complete 0 select (by simp) dis,rfl⟩

end E19Seven
end

/- Source module SevenPromotion -/
section
namespace E19Seven

/-- Mark each selected occurrence by adding the seventh row's bit. The
selected occurrences may be chosen in any order, including when several
point columns have the same one-bit signature. -/
theorem move_selected (selected base unmarked : List Nat)
    (split : base.Perm (selected ++ unmarked)) :
    (selected.foldl (fun xs m => (64+m)::xs.erase m) base).Perm
      (selected.map (64+·) ++ unmarked) := by
  induction selected generalizing base unmarked with
  | nil => simpa using split
  | cons m ms ih =>
    have cut : (base.erase m).Perm (ms++unmarked) := by
      simpa using split.erase m
    have updated : ((64+m)::base.erase m).Perm (ms++(64+m)::unmarked) :=
      (cut.cons (64+m)).trans List.perm_middle.symm
    exact (ih _ _ updated).trans List.perm_middle

/-- A full seven-bit point column is either a marked base point, an
unmarked base point, or a new point of the seventh line. -/
structure ColumnSplit where
  marked : List Nat
  unmarked : List Nat
  newPoints : Nat

def splitColumns : List Nat → ColumnSplit
  | [] => ⟨[],[],0⟩
  | p::ps =>
    let s := splitColumns ps
    if p<64 then ⟨s.marked,p::s.unmarked,s.newPoints⟩
    else if p=64 then ⟨s.marked,s.unmarked,s.newPoints+1⟩
    else ⟨(p-64)::s.marked,s.unmarked,s.newPoints⟩

theorem split_columns_sound (cols : List Nat) :
    cols.Perm ((splitColumns cols).marked.map (64+·) ++
      ((splitColumns cols).unmarked ++ List.replicate (splitColumns cols).newPoints 64)) := by
  induction cols with
  | nil => exact List.Perm.refl []
  | cons p ps ih =>
    by_cases lo : p<64
    · simp only [splitColumns,if_pos lo]
      exact (ih.cons p).trans List.perm_middle.symm
    · by_cases eq : p=64
      · subst p
        simp only [splitColumns,if_neg lo]
        exact (ih.cons 64).trans
          (List.perm_middle.symm.trans
            (List.perm_middle.symm.append_left _))
      · have e : 64+(p-64)=p := by omega
        simpa only [splitColumns,if_neg lo,if_neg eq,List.map_cons,List.cons_append,e] using ih.cons p

/-- The planner's promoted columns are precisely the actual multiset,
once its base columns, marked columns, and unused points are identified. -/
theorem promoted_matches (core counts selected actual : List Nat)
    (choose : selected.Perm (splitColumns actual).marked)
    (base : (baseSites core counts).Perm (selected ++ (splitColumns actual).unmarked))
    (newPoints : outside core counts = (splitColumns actual).newPoints) :
    (promoted core counts selected).Perm actual := by
  unfold promoted
  apply (List.mergeSort_perm _ _).trans
  rw [newPoints]
  have moved := move_selected selected _ _ base
  have marked := ((choose.map (64+·)).append_right (splitColumns actual).unmarked)
  have both := (moved.trans marked).append_right (List.replicate (splitColumns actual).newPoints 64)
  apply both.trans
  rw [List.append_assoc]
  exact (split_columns_sound actual).symm

end E19Seven
end

/- Source module SevenSelection -/
section
namespace E19Seven

def normalizeSelection (allowed marked : List Nat) :=
  allowed.filter (fun p => decide (p∈marked))

theorem normalized_selection (allowed marked : List Nat)
    (allowedDistinct : allowed.Nodup) (markedDistinct : marked.Nodup)
    (subset : ∀ p∈marked,p∈allowed) :
    (normalizeSelection allowed marked).Perm marked := by
  apply (List.perm_ext_iff_of_nodup (allowedDistinct.filter _) markedDistinct).mpr
  intro a
  exact ⟨fun h=>of_decide_eq_true (List.mem_filter.mp h).2,
    fun h=>List.mem_filter.mpr ⟨subset a h,decide_eq_true h⟩⟩

/-- A sorted witness for the seventh line is obtained by filtering the previous
six-line point types. Its existence follows from membership and pointwise
linearity; no previously chosen enumeration order is required. -/
theorem geometry_plan_coverage (core counts actual : List Nat)
    (hc : core∈cores) (fits : Fits (degrees core) counts)
    (sites : (baseSites core counts).length≤13)
    (costCap : spentCost core counts+2≤23)
    (allowedDistinct : (options core counts).Nodup)
    (markedDistinct : (splitColumns actual).marked.Nodup)
    (inOptions : ∀ p∈(splitColumns actual).marked,p∈options core counts)
    (disjoint : ∀ a∈(splitColumns actual).marked,∀ b∈(splitColumns actual).marked,
      a≠b → a &&& b=0)
    (unmarked : (baseSites core counts).Perm
      ((splitColumns actual).marked++(splitColumns actual).unmarked))
    (newPoints : outside core counts = (splitColumns actual).newPoints)
    (lo : 3≤(splitColumns actual).marked.length+(splitColumns actual).newPoints)
    (hi : (splitColumns actual).marked.length+(splitColumns actual).newPoints≤5)
    (budget : spentCost core counts+
      cost ((splitColumns actual).marked.length+(splitColumns actual).newPoints)≤23) :
    ∃ cols∈sevenColumns,cols.Perm actual := by
  let marked := (splitColumns actual).marked
  let choice := normalizeSelection (options core counts) marked
  have perm : choice.Perm marked := normalized_selection _ _ allowedDistinct markedDistinct inOptions
  have nd : choice.Nodup := allowedDistinct.filter _
  have pairwise : choice.Pairwise (fun a b => a &&& b=0) := by
    apply nd.imp_of_mem
    intro a b ha hb ne
    exact disjoint a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb) ne
  have len : choice.length+outside core counts = marked.length+(splitColumns actual).newPoints := by
    rw [perm.length_eq,newPoints]
  refine ⟨promoted core counts choice,?_,?_⟩
  · apply plan_visited core counts choice hc fits sites costCap List.filter_sublist pairwise
    · rwa [len]
    · rwa [len]
    · rwa [len]
  · exact promoted_matches core counts choice actual perm
      (unmarked.trans (perm.symm.append_right _)) newPoints

end E19Seven
end

/- Source module EightNormalizedStep -/
section
namespace Erdos19.EightSearch

/-- Selecting one old type moves exactly one occurrence with that type to
the next half of the incidence mask range. -/
theorem markFirst_perm (bit m : Nat) (xs : List Nat) (member : m∈xs) :
    (markFirst bit m xs).Perm ((m+bit)::xs.erase m) := by
  induction xs with
  | nil => simp at member
  | cons a xs ih =>
    by_cases same : a=m
    · subst a
      simp [markFirst]
    · have tail : m∈xs := (List.mem_cons.mp member).resolve_left same.symm
      have exchange := ((ih tail).cons a).trans (List.Perm.swap (m+bit) a (xs.erase m))
      simpa [markFirst,same,same.symm,List.erase_cons] using exchange

/-- The output multiset is independent of which occurrences are moved first. -/
theorem move_firsts (bit : Nat) (selected before rest : List Nat)
    (partition : before.Perm (selected++rest)) :
    (selected.foldl (fun xs m => markFirst bit m xs) before).Perm
      (selected.map (·+bit) ++ rest) := by
  induction selected generalizing before rest with
  | nil => simpa using partition
  | cons m ms ih =>
    have present : m∈before := partition.mem_iff.mpr (by simp)
    have cut : (before.erase m).Perm (ms++rest) := by simpa using partition.erase m
    have updated := (markFirst_perm bit m before present).trans
      ((cut.cons (m+bit)).trans List.perm_middle.symm)
    exact (ih _ _ updated).trans List.perm_middle

/-- Any physical row addition with distinct, pairwise-disjoint occupied
types is visited by the executable first-occurrence search. New zero-type
points enter with their full multiplicity, including on the seventh line. -/
theorem normalized_addition (bit spent fresh : Nat) (last : Bool)
    (before marked unmarked : List Nat)
    (partition : before.Perm (marked++unmarked)) (distinct : marked.Nodup)
    (separate : ∀ x∈marked,∀ y∈marked,x≠y → x &&& y=0)
    (small : 3≤marked.length+fresh) (large : marked.length+fresh≤5)
    (space : before.length+fresh≤13)
    (budget : spent+E19Seven.cost (marked.length+fresh)+(if last then 0 else 2)≤23)
    (full : last=false ∨ before.length+fresh=13) :
    ∃ after, (after,spent+E19Seven.cost (marked.length+fresh))∈appendLine bit last before spent ∧
      after.Perm ((marked.map (·+bit) ++ unmarked) ++ List.replicate fresh bit) := by
  let selection := E19Seven.normalizeSelection (oldTypes before) marked
  have choose : selection.Perm marked := by
    apply E19Seven.normalized_selection _ _ (nodup_oldTypes _) distinct
    intro x hx
    exact mem_oldTypes.mpr (partition.mem_iff.mpr (List.mem_append_left _ hx))
  have dis : selection.Pairwise (fun x y => x &&& y=0) := by
    have nodup : selection.Nodup := (nodup_oldTypes before).filter _
    apply nodup.imp_of_mem
    intro x y hx hy ne
    exact separate x (choose.mem_iff.mp hx) y (choose.mem_iff.mp hy) ne
  have chosen := E19Seven.site_choices_complete 0 (show selection.Sublist (oldTypes before)
    from List.filter_sublist) (by simp) dis
  let moved := selection.foldl (fun xs m => markFirst bit m xs) before
  refine ⟨moved++List.replicate fresh bit,?_,?_⟩
  · unfold appendLine
    apply List.mem_flatMap.mpr
    refine ⟨selection.length,List.mem_range.mpr (by have e:=choose.length_eq; omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨selection,chosen,List.mem_filterMap.mpr ⟨fresh,?_,?_⟩⟩
    · apply List.mem_range.mpr
      have e:=choose.length_eq
      omega
    · simp [choose.length_eq,small,space,budget,full,moved]
  · have a := move_firsts bit selection before unmarked
        (partition.trans (choose.symm.append_right _))
    exact (a.trans ((choose.map (·+bit)).append_right _)).append_right _

end Erdos19.EightSearch
end

/- Source module EightMarkings -/
section
namespace Erdos19.EightExtend

/-- Decorate one incidence bit at each point. Repeated signatures can be
decorated independently, since their points may lie on different new lines. -/
inductive Marked (bit : Nat) : List Nat → List Nat → Prop
  | nil : Marked bit [] []
  | cons {a b : Nat} {xs ys : List Nat} (value : b=a ∨ b=a+bit)
      (tail : Marked bit xs ys) : Marked bit (a::xs) (b::ys)

def markings (bit : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | a::rest =>
    let tails:=markings bit rest
    tails.map (a::·) ++ tails.map ((a+bit)::·)

theorem Marked.enumerated {bit : Nat} {xs ys : List Nat} (h : Marked bit xs ys) :
    ys ∈ markings bit xs := by
  induction h with
  | nil => simp [markings]
  | cons value _ ih =>
    rcases value with h|h
    · subst_vars
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · subst_vars
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

/-- Every concrete decoration of an arbitrary ordering is represented for a
chosen ordering of the old incidence multiset, including repeated signatures. -/
theorem Marked.reorder {bit : Nat} {xs rep ys : List Nat} (equiv : xs.Perm rep)
    (h : Marked bit xs ys) : ∃ zs, Marked bit rep zs ∧ ys.Perm zs := by
  induction equiv generalizing ys with
  | nil =>
    cases h
    exact ⟨[],.nil,.nil⟩
  | cons a _ ih =>
    cases h with
    | cons value rest =>
      obtain ⟨tail,marked,eq⟩:=ih rest
      exact ⟨_,.cons value marked,.cons _ eq⟩
  | swap a b tail =>
    cases h with
    | cons one rest =>
      cases rest with
      | cons two remaining => exact ⟨_,.cons two (.cons one remaining),.swap ..⟩
  | trans _ _ left right =>
    obtain ⟨mid,hm,pm⟩:=left h
    obtain ⟨last,hl,pl⟩:=right hm
    exact ⟨last,hl,pm.trans pl⟩

def promote (value bit : Nat) (on : Bool) := if on then value+bit else value

theorem observed {α : Type*} (pts : List α) (signature : α → Nat) (bit : Nat) (on : α → Bool) :
    Marked bit (pts.map signature) (pts.map fun x => promote (signature x) bit (on x)) := by
  induction pts with
  | nil => exact .nil
  | cons x xs ih =>
    apply Marked.cons _ ih
    cases h : on x <;> simp [promote,h]

/-- The eighth line is marked after the seventh; either can share an outside
point or a previously nonempty point with the other. The proof uses no
distinctness assumption on incidence signatures. -/
theorem two_line_extension_coverage {α : Type*} (points : List α)
    (signature : α → Nat) (seventh eighth : α → Bool)
    (base : List Nat) (known : (points.map signature).Perm base) :
    ∃ middle ∈ markings 64 base, ∃ last ∈ markings 128 middle,
      (points.map fun x => promote (promote (signature x) 64 (seventh x)) 128 (eighth x)).Perm last := by
  let seven:=fun x => promote (signature x) 64 (seventh x)
  obtain ⟨middle,marked,equivalent⟩ := Marked.reorder known (observed points signature 64 seventh)
  obtain ⟨last,marked',result⟩ := Marked.reorder equivalent (observed points seven 128 eighth)
  exact ⟨middle,marked.enumerated,last,marked'.enumerated,result⟩

end Erdos19.EightExtend
end

/- Source module EightObservedStep -/
section
namespace Erdos19.EightSearch
open EightExtend

structure ObservedRow where
  marked : List Nat
  unmarked : List Nat
  fresh : Nat

def observe (sig : Nat → Nat) (on : Nat → Bool) : List Nat → ObservedRow
  | [] => ⟨[],[],0⟩
  | p::ps =>
    let s:=observe sig on ps
    if on p then
      if sig p=0 then {s with fresh:=s.fresh+1}
      else {s with marked:=sig p::s.marked}
    else if sig p=0 then s else {s with unmarked:=sig p::s.unmarked}

def occupied (points : List Nat) (sig : Nat → Nat) :=
  (points.map sig).filter (fun m => m!=0)

theorem old_partition (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool) :
    (occupied points sig).Perm ((observe sig on points).marked++(observe sig on points).unmarked) := by
  induction points with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
    cases selected : on p with
    | false =>
      by_cases z : sig p=0
      · simpa [occupied,observe,selected,z] using ih
      · simpa [occupied,observe,selected,z] using (ih.cons (sig p)).trans List.perm_middle.symm
    | true =>
      by_cases z : sig p=0
      · simpa [occupied,observe,selected,z] using ih
      · simpa [occupied,observe,selected,z] using ih.cons (sig p)

theorem new_partition (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool)
    (bit : Nat) (positive : 0<bit) :
    (occupied points (fun p => promote (sig p) bit (on p))).Perm
      ((observe sig on points).marked.map (·+bit) ++
       ((observe sig on points).unmarked ++ List.replicate (observe sig on points).fresh bit)) := by
  induction points with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
    cases chosen : on p with
    | false =>
      by_cases z : sig p=0
      · simpa [occupied,observe,promote,chosen,z] using ih
      · simpa [occupied,observe,promote,chosen,z] using (ih.cons (sig p)).trans List.perm_middle.symm
    | true =>
      by_cases z : sig p=0
      · have moved := (ih.cons bit).trans
          (List.perm_middle.symm.trans (List.perm_middle.symm.append_left _))
        simpa [occupied,observe,promote,chosen,z,Nat.ne_of_gt positive,List.replicate_succ] using moved
      · have nz : sig p+bit≠0 := by omega
        simpa [occupied,observe,promote,chosen,z,nz] using ih.cons (sig p+bit)

theorem observation_size (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool) :
    (observe sig on points).marked.length+(observe sig on points).fresh=points.countP on := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    cases mark : on p <;> by_cases z : sig p=0 <;>
      simp [observe,mark,z,List.countP_cons] at * <;> omega

private theorem marked_list (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool) :
    (observe sig on points).marked =
      (points.filter (fun p => on p && (sig p!=0))).map sig := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    cases h : on p <;> by_cases z : sig p=0 <;> simp [observe,h,z,ih]

private theorem distinct_map (xs : List Nat) (sig : Nat → Nat) (nd : xs.Nodup)
    (inj : ∀ p∈xs,∀ q∈xs,sig p=sig q → p=q) : (xs.map sig).Nodup := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨absent,tail⟩:=List.nodup_cons.mp nd
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro member
    obtain ⟨q,hq,eq⟩:=List.mem_map.mp member
    have same := inj p (by simp) q (by simp [hq]) eq.symm
    exact absent (same.symm ▸ hq)

theorem marking_disjoint (points : List Nat) (sig : Nat → Nat) (on : Nat → Bool)
    (nd : points.Nodup) (linear : ∀ p∈points,∀ q∈points,p≠q →
      on p=true → on q=true → sig p &&& sig q=0) :
    let marked:=(observe sig on points).marked
    marked.Nodup ∧ ∀ m∈marked,∀ n∈marked,m≠n → m &&& n=0 := by
  dsimp only
  rw [marked_list]
  let picked:=points.filter (fun p => on p && (sig p!=0))
  have member {p} (h : p∈picked) : p∈points ∧ on p=true ∧ sig p≠0 := by
    simpa [picked] using h
  constructor
  · apply distinct_map picked sig (nd.filter _)
    intro p hp q hq same
    by_contra different
    have zero := linear p (member hp).1 q (member hq).1 different (member hp).2.1 (member hq).2.1
    rw [same,Nat.and_self] at zero
    exact (member hq).2.2 zero
  · intro m hm n hn ne
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hn
    exact linear p (member hp).1 q (member hq).1 (fun h => ne (congrArg sig h))
      (member hp).2.1 (member hq).2.1

/-- Completeness of either executable extension step for an actual point
set. Repeated columns, unused points, and permuted old columns are allowed. -/
theorem visit_observed_row (bit spent : Nat) (last : Bool)
    (points before : List Nat) (sig : Nat → Nat) (on : Nat → Bool)
    (positive : 0<bit) (distinct : points.Nodup)
    (same : before.Perm (occupied points sig))
    (linear : ∀ p∈points,∀ q∈points,p≠q → on p=true → on q=true → sig p &&& sig q=0)
    (small : 3≤points.countP on) (large : points.countP on≤5)
    (space : (occupied points (fun p => promote (sig p) bit (on p))).length≤13)
    (budget : spent+E19Seven.cost (points.countP on)+(if last then 0 else 2)≤23)
    (full : last=false ∨ (occupied points (fun p => promote (sig p) bit (on p))).length=13) :
    ∃ after, (after,spent+E19Seven.cost (points.countP on))∈appendLine bit last before spent ∧
      after.Perm (occupied points (fun p => promote (sig p) bit (on p))) := by
  let s:=observe sig on points
  have old := same.trans (old_partition points sig on)
  have next := new_partition points sig on bit positive
  have oldLength := old.length_eq
  have newLength := next.length_eq
  simp only [List.length_append,List.length_map,List.length_replicate] at oldLength newLength
  have total : before.length+s.fresh =
      (occupied points (fun p => promote (sig p) bit (on p))).length := by
    dsimp [s]
    omega
  obtain ⟨nd,disjoint⟩:=marking_disjoint points sig on distinct linear
  have cardinality := observation_size points sig on
  obtain ⟨after,hit,aligned⟩ := normalized_addition bit spent s.fresh last before s.marked s.unmarked
    old nd disjoint (by simpa only [s,cardinality] using small)
    (by simpa only [s,cardinality] using large) (by simpa only [total] using space)
    (by simpa only [s,cardinality] using budget) (by simpa only [total] using full)
  refine ⟨after,?_,?_⟩
  · simpa only [s,cardinality] using hit
  · exact aligned.trans (by simpa only [s,List.append_assoc] using next.symm)

end Erdos19.EightSearch
end

/- Source module SevenPrivateSites -/
section
namespace E19Seven

def singles : List Nat := [1,2,4,8,16,32]
def multiplicities (privateSites : List Nat) :=
  [privateSites.count 1, privateSites.count 2, privateSites.count 4,
   privateSites.count 8, privateSites.count 16, privateSites.count 32]

private theorem nonempty_signature : ∀ m : Fin 64,
    m.val≠0 → m.val∉highSites → m.val∈singles := by decide +kernel

theorem partition_filter (xs : List Nat) (f : Nat → Bool) :
    xs.Perm ((xs.filter f)++(xs.filter fun a=>!(f a))) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases val : f a with
    | true => simpa [val] using ih.cons a
    | false => simpa [val] using (ih.cons a).trans List.perm_middle.symm

private theorem histogram_count (keys xs : List Nat) (v : Nat) :
    (keys.flatMap fun k => List.replicate (xs.count k) k).count v =
    keys.count v * xs.count v := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    by_cases same : k=v
    · subst k
      simp [ih,Nat.add_mul,Nat.add_comm]
    · simp [ih,List.count_replicate,same]

theorem histogram_complete (keys xs : List Nat) (nodup : keys.Nodup)
    (recorded : ∀ k∈xs,k∈keys) :
    (keys.flatMap fun k => List.replicate (xs.count k) k).Perm xs := by
  apply List.perm_iff_count.mpr
  intro k
  rw [histogram_count,nodup.count]
  by_cases h : k∈keys
  · simp [h]
  · have absent : k∉xs := fun hx => h (recorded k hx)
    simp [h,List.count_eq_zero.mpr absent]

theorem private_buckets (core low : List Nat) :
    baseSites core (multiplicities low) =
    core++(singles.flatMap fun k => List.replicate (low.count k) k) := rfl

/-- Every nonzero six-bit point column is either an intersection represented
once in the core, or belongs to one of the six private-point buckets. -/
theorem base_recovers (actual core : List Nat)
    (bounded : ∀ x∈actual, x≠0 ∧ x<64)
    (coversHigh : core.Perm (actual.filter (fun x=>decide (x∈highSites)))) :
    let low := actual.filter (fun x=>!(decide (x∈highSites)))
    (baseSites core (multiplicities low)).Perm actual := by
  let f := fun x : Nat => decide (x∈highSites)
  let low := actual.filter fun x => !(f x)
  change (baseSites core (multiplicities low)).Perm actual
  rw [private_buckets]
  apply (coversHigh.append (histogram_complete singles low (by decide +kernel) ?_)).trans
  · exact (partition_filter actual f).symm
  · intro k hk
    obtain ⟨mem,out⟩ := List.mem_filter.mp hk
    obtain ⟨ne,lt⟩ := bounded k mem
    exact nonempty_signature ⟨k,lt⟩ ne (by simpa [f] using out)

end E19Seven
end

/- Source module SevenColumns -/
section
namespace E19Seven

def distinctRows : List Nat → List Nat
  | [] => []
  | x::xs => if x∈xs then distinctRows xs else x::distinctRows xs

@[simp] theorem mem_distinctRows {m : Nat} (xs : List Nat) :
    m∈distinctRows xs ↔ m∈xs := by
  induction xs with
  | nil => simp [distinctRows]
  | cons x xs ih =>
    by_cases h : x∈xs
    · rw [distinctRows,if_pos h,ih]
      simp only [List.mem_cons]
      exact ⟨Or.inr,fun hh => hh.elim (fun e => e ▸ h) id⟩
    · simp [distinctRows,h,ih]

theorem distinctRows_nodup (xs : List Nat) : (distinctRows xs).Nodup := by
  induction xs with
  | nil => simp [distinctRows]
  | cons x xs ih =>
    by_cases h : x∈xs <;> simp [distinctRows,h,ih]

theorem distinctRows_length (xs : List Nat) : (distinctRows xs).length≤xs.length := by
  induction xs with
  | nil => simp [distinctRows]
  | cons x xs ih =>
    by_cases h : x∈xs
    · simp [distinctRows,h]; omega
    · simpa [distinctRows,h] using ih

def intersectionTypes (points : List Nat) (signature : Nat → Nat) :=
  distinctRows ((points.map signature).filter (fun m => decide (m∈highSites)))

theorem type_mem (points : List Nat) (signature : Nat → Nat) (m : Nat) :
    m∈intersectionTypes points signature ↔
      (∃ p∈points, signature p=m) ∧ m∈highSites := by
  simp [intersectionTypes]

theorem geometric_pair_range {m q : Nat} (small : m<64) (h : q∈pairCells m) :
    q∈List.range 15 := by
  rw [table_cells_geometric ⟨m,small⟩] at h
  exact (List.mem_filter.mp h).1

theorem large_of_pair {m q : Nat} (small : m<64) (h : q∈pairCells m) :
    m∈highSites := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr small,?_⟩
  cases e : pairCells m with
  | nil => rw [e] at h; cases h
  | cons => rfl

/-- A geometric clique of six mutually meeting linear blocks on at most
thirteen points gives one of the enumerated exact covers of the fifteen
unordered pairs, up to the order of their intersection points. -/
theorem six_clique_capture (points : List Nat) (signature : Nat → Nat)
    (card : points.length≤13) (small : ∀ p∈points, signature p<64)
    (meet : ∀ q∈List.range 15, ∃ p∈points, q∈pairCells (signature p))
    (linear : ∀ x∈points, ∀ y∈points, ∀ q, q∈pairCells (signature x) →
      q∈pairCells (signature y) → x=y) :
    ∃ core∈cores, core.Perm (intersectionTypes points signature) := by
  let rows := intersectionTypes points signature
  have room : rows.length≤13 := by
    apply Nat.le_trans (distinctRows_length _)
    exact Nat.le_trans (List.length_filter_le _ _)
      (by simpa using card)
  apply exact_partition_visited highSites pairCells 13 (List.range 15) rows room
  refine ⟨distinctRows_nodup _,?_,?_,?_,?_,?_⟩
  · intro r hr
    exact ((type_mem _ _ _).mp hr).2
  · intro r hr
    have high := ((type_mem _ _ _).mp hr).2
    have nonempty := (List.mem_filter.mp high).2
    cases e : pairCells r with
    | nil => simp [e] at nonempty
    | cons q qs => exact ⟨q,by simp⟩
  · intro r hr q hq
    obtain ⟨⟨p,hp,rfl⟩,_⟩ := (type_mem _ _ _).mp hr
    exact geometric_pair_range (small p hp) hq
  · intro q hq
    obtain ⟨p,hp,hit⟩ := meet q hq
    refine ⟨signature p,(type_mem _ _ _).mpr ⟨⟨p,hp,rfl⟩,large_of_pair (small p hp) hit⟩,hit⟩
  · intro a ha b hb q qa qb
    obtain ⟨⟨x,hx,rfl⟩,_⟩ := (type_mem _ _ _).mp ha
    obtain ⟨⟨y,hy,rfl⟩,_⟩ := (type_mem _ _ _).mp hb
    exact congrArg signature (linear x hx y hy q qa qb)

end E19Seven
end

/- Source module SevenGeometry -/
section
namespace E19Seven

def sixBits (a b c d e f : Bool) : Nat :=
  (if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+
  (if d then 8 else 0)+(if e then 16 else 0)+(if f then 32 else 0)

private theorem six_bound : ∀ a b c d e f : Bool,sixBits a b c d e f<64 := by decide +kernel

private theorem six_test : ∀ a b c d e f : Bool,∀ i : Fin 6,
    (sixBits a b c d e f).testBit i.val=([a,b,c,d,e,f][i.val]!) := by decide +kernel

def signature (inc : Nat → Nat → Bool) (p : Nat) :=
  sixBits (inc 0 p) (inc 1 p) (inc 2 p) (inc 3 p) (inc 4 p) (inc 5 p)

theorem signature_range (inc : Nat → Nat → Bool) (p : Nat) : signature inc p<64 :=
  six_bound _ _ _ _ _ _

theorem signature_bit (inc : Nat → Nat → Bool) (p i : Nat) (hi : i<6) :
    (signature inc p).testBit i=inc i p := by
  rw [signature,six_test _ _ _ _ _ _ ⟨i,hi⟩]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases cases with h|h|h|h|h|h <;> subst i <;> rfl

private theorem pair_bounds : ∀ j : Fin 15,
    (linePairs[j.val]!).1<(linePairs[j.val]!).2 ∧ (linePairs[j.val]!).2<6 := by decide +kernel

theorem signature_pair (inc : Nat → Nat → Bool) (p q : Nat) (bound : q<15) :
    q∈pairCells (signature inc p) ↔
    inc (linePairs[q]!).1 p=true ∧ inc (linePairs[q]!).2 p=true := by
  obtain ⟨lt,hi⟩ := pair_bounds ⟨q,bound⟩
  rw [table_cells_geometric ⟨_,signature_range inc p⟩]
  change q∈(List.range 15).filter (fun j =>
    (signature inc p).testBit (linePairs[j]!).1 && (signature inc p).testBit (linePairs[j]!).2) ↔ _
  simp only [List.mem_filter,List.mem_range,bound,true_and,Bool.and_eq_true]
  rw [signature_bit inc p _ (Nat.lt_trans lt hi),signature_bit inc p _ hi]

/-- For incidence given directly by geometric line membership, the
six-clique hypotheses imply that the column exact-cover algorithm visits
the geometry, independently of how the thirteen points were named. -/
theorem geometric_six_clique (points : List Nat) (inc : Nat → Nat → Bool)
    (card : points.length≤13)
    (meet : ∀ i j : Nat, i<j → j<6 → ∃ p∈points, inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat, i<j → j<6 → ∀ x∈points, ∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y) :
    ∃ core∈cores, core.Perm (intersectionTypes points (signature inc)) := by
  apply six_clique_capture points _ card (fun p _ => signature_range inc p)
  · intro q hq
    have bound := List.mem_range.mp hq
    obtain ⟨lt,hi⟩ := pair_bounds ⟨q,bound⟩
    obtain ⟨p,hp,hit⟩ := meet _ _ lt hi
    exact ⟨p,hp,(signature_pair _ _ _ bound).mpr hit⟩
  · intro x hx y hy q hqx hqy
    have bound := List.mem_range.mp (geometric_pair_range (signature_range inc x) hqx)
    obtain ⟨lt,hi⟩ := pair_bounds ⟨q,bound⟩
    obtain ⟨ix,jx⟩ := (signature_pair _ _ _ bound).mp hqx
    obtain ⟨iy,jy⟩ := (signature_pair _ _ _ bound).mp hqy
    exact linear _ _ lt hi x hx y hy ix jx iy jy

end E19Seven
end

/- Source module SevenObserved -/
section
namespace E19Seven

def addSeventh (old : Nat → Nat) (on : Nat → Bool) (p : Nat) :=
  if on p then 64+old p else old p

def occupiedBase (points : List Nat) (old : Nat → Nat) :=
  (points.map old).filter (fun m => m != 0)

theorem observed_base (points : List Nat) (old : Nat → Nat) (on : Nat → Bool)
    (bounded : ∀ p∈points,old p<64)
    (full : ∀ p∈points,old p=0 → on p=true) :
    let s := splitColumns (points.map (addSeventh old on))
    (occupiedBase points old).Perm (s.marked++s.unmarked) := by
  induction points with
  | nil => exact List.Perm.refl []
  | cons p ps ih =>
    have h := bounded p (by simp)
    have rem := ih (fun x hx => bounded x (by simp [hx])) (fun x hx => full x (by simp [hx]))
    cases mark : on p with
    | false =>
      have pos : old p≠0 := by
        intro zero
        have op := full p (by simp) zero
        rw [mark] at op
        cases op
      simpa [occupiedBase,addSeventh,mark,splitColumns,h,pos]
        using (rem.cons (old p)).trans List.perm_middle.symm
    | true =>
      by_cases zero : old p=0
      · simpa [occupiedBase,addSeventh,mark,splitColumns,zero] using rem
      · have notLow : ¬64+old p<64 := by omega
        have unequal : 64+old p≠64 := by omega
        simpa [occupiedBase,addSeventh,mark,splitColumns,zero,notLow,unequal]
          using rem.cons (old p)

theorem split_size (cols : List Nat) :
    (splitColumns cols).marked.length + (splitColumns cols).unmarked.length +
      (splitColumns cols).newPoints=cols.length := by
  induction cols with
  | nil => rfl
  | cons p ps ih =>
    by_cases lo : p<64
    · simp [splitColumns,lo]; omega
    · by_cases eq : p=64 <;> simp [splitColumns,lo,eq] <;> omega

theorem observed_outside (core counts actual : List Nat)
    (full : actual.length=13)
    (base : (baseSites core counts).Perm
      ((splitColumns actual).marked++(splitColumns actual).unmarked)) :
    outside core counts=(splitColumns actual).newPoints := by
  unfold outside
  have a:=base.length_eq
  simp only [List.length_append] at a
  have b:=split_size actual
  omega

theorem occupied_high (points : List Nat) (old : Nat → Nat) :
    (occupiedBase points old).filter (fun x => decide (x∈highSites)) =
    (points.map old).filter (fun x => decide (x∈highSites)) := by
  unfold occupiedBase
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases zero : x=0
  · subst x
    have out : 0∉highSites := by decide +kernel
    simp [out]
  · simp [zero]

end E19Seven
end

/- Source module SevenDegrees -/
section
namespace E19Seven

theorem private_degree (core low : List Nat) (i : Nat) (small : i<6) :
    degreeAt (baseSites core (multiplicities low)) i =
      degreeAt core i + low.count (2^i) := by
  rw [private_buckets]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases cases with h|h|h|h|h|h <;> subst i <;>
    simp +decide [degreeAt,singles,List.flatMap_cons,List.countP_replicate]

theorem observed_degree (points : List Nat) (inc : Nat → Nat → Bool) (i : Nat) (small : i<6) :
    degreeAt (occupiedBase points (signature inc)) i = points.countP (inc i) := by
  induction points with
  | nil => simp [occupiedBase,degreeAt]
  | cons p ps ih =>
    have eq := signature_bit inc p i small
    by_cases z : signature inc p=0
    · have zero : inc i p=false := by rw [←eq,z]; simp
      simpa [occupiedBase,degreeAt,List.countP_cons,z,zero] using ih
    · cases bit : inc i p <;>
        simp [occupiedBase,degreeAt,z,eq,bit] at ih ⊢ <;> omega

/-- The six measured line sizes determine the admissibility of the private
buckets. Each base point contributes exactly the corresponding bit. -/
theorem fits_from_geometry (core low points : List Nat) (inc : Nat → Nat → Bool)
    (base : (baseSites core (multiplicities low)).Perm (occupiedBase points (signature inc)))
    (bounds : ∀ i : Fin 6,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5) :
    Fits (degrees core) (multiplicities low) := by
  have bound (i : Nat) (hi : i<6) :
      3≤degreeAt core i+low.count (2^i) ∧ degreeAt core i+low.count (2^i)≤5 := by
    rw [←private_degree core low i hi]
    have eq : degreeAt (baseSites core (multiplicities low)) i =
        degreeAt (occupiedBase points (signature inc)) i := base.countP_eq _
    rw [eq,observed_degree points inc i hi]
    exact bounds ⟨i,hi⟩
  exact Fits.cons (bound 0 (by decide)).1 (bound 0 (by decide)).2
    (Fits.cons (bound 1 (by decide)).1 (bound 1 (by decide)).2
    (Fits.cons (bound 2 (by decide)).1 (bound 2 (by decide)).2
    (Fits.cons (bound 3 (by decide)).1 (bound 3 (by decide)).2
    (Fits.cons (bound 4 (by decide)).1 (bound 4 (by decide)).2
    (Fits.cons (bound 5 (by decide)).1 (bound 5 (by decide)).2 Fits.nil)))))

end E19Seven
end

/- Source module SevenCost -/
section
namespace E19Seven

def earlierSizes (ps : List Nat) (inc : Nat → Nat → Bool) :=
  (List.range 6).map (fun i=>ps.countP (inc i))

theorem measured_costs (core low ps : List Nat) (inc : Nat → Nat → Bool)
    (base : (baseSites core (multiplicities low)).Perm (occupiedBase ps (signature inc))) :
    spentCost core (multiplicities low)=((earlierSizes ps inc).map cost).sum := by
  have size (i : Nat) (small : i<6) :
      degreeAt core i + low.count (2^i) = ps.countP (inc i) := by
    rw [←private_degree core low i small]
    have eq : degreeAt (baseSites core (multiplicities low)) i =
        degreeAt (occupiedBase ps (signature inc)) i := base.countP_eq _
    rw [eq,observed_degree ps inc i small]
  have sizes : List.zipWith (·+·) (degrees core) (multiplicities low)=earlierSizes ps inc := by
    change [degreeAt core 0+low.count (2^0),degreeAt core 1+low.count (2^1),
      degreeAt core 2+low.count (2^2),degreeAt core 3+low.count (2^3),
      degreeAt core 4+low.count (2^4),degreeAt core 5+low.count (2^5)]=_
    rw [size 0 (by decide),size 1 (by decide),size 2 (by decide),
      size 3 (by decide),size 4 (by decide),size 5 (by decide)]
    rfl
  simp only [spentCost,sizes]

theorem measured_last_size (points : List Nat) (old : Nat → Nat) (on : Nat → Bool)
    (bound : ∀ p∈points, old p<64) :
    let s := splitColumns (points.map (addSeventh old on))
    s.marked.length+s.newPoints=points.countP on := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    have small:=bound p (by simp)
    have rest:=ih (fun x hx=>bound x (by simp [hx]))
    cases choice:on p with
    | false => simpa [addSeventh,splitColumns,choice,small,List.countP_cons] using rest
    | true =>
      by_cases zero : old p=0
      · simp [addSeventh,splitColumns,choice,zero]
        omega
      · have lower : ¬64+old p<64 := by omega
        simp [addSeventh,splitColumns,choice,lower,zero]
        omega

theorem last_cost_min (n : Nat) (lo : 3≤n) (hi : n≤5) : 2≤cost n := by
  have cases : n=3 ∨ n=4 ∨ n=5 := by omega
  rcases cases with h|h|h <;> subst n <;> decide

end E19Seven
end

/- Source module SevenUnique -/
section
namespace E19Seven

theorem distinctRows_of_nodup (xs : List Nat) (h : xs.Nodup) : distinctRows xs=xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp h
    simp [distinctRows,absent,ih tail]

private theorem filtered_image_distinct (ps : List Nat) (fn : Nat → Nat) (keep : Nat → Bool)
    (distinct : ps.Nodup)
    (inj : ∀ x∈ps,∀ y∈ps, fn x=fn y → keep (fn x)=true → x=y) :
    ((ps.map fn).filter keep).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have nd := List.nodup_cons.mp distinct
    have sub : ((ps.map fn).filter keep).Nodup := ih nd.2
      (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))
    cases h : keep (fn p) with
    | false => simpa [h] using sub
    | true =>
      simp only [List.map_cons,List.filter_cons,h,if_true,List.nodup_cons]
      refine ⟨?_,sub⟩
      intro found
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp (List.mem_filter.mp found).1
      have same := inj p (by simp) y (by simp [hy]) eq.symm h
      exact nd.1 (same.symm ▸ hy)

theorem high_has_pair (r : Nat) (h : r∈highSites) : ∃ q,q∈pairCells r := by
  have pos := (List.mem_filter.mp h).2
  cases eq : pairCells r with
  | nil => simp [eq] at pos
  | cons q _ => exact ⟨q,by simp⟩

/-- Linearity ensures each multi-line point signature occurs only once,
so removing duplicate types in the exact-cover search loses no point. -/
theorem intersection_multiset (ps : List Nat) (fn : Nat → Nat) (distinct : ps.Nodup)
    (linear : ∀ x∈ps, ∀ y∈ps, ∀ q, q∈pairCells (fn x) → q∈pairCells (fn y) → x=y) :
    intersectionTypes ps fn = (ps.map fn).filter (fun x => decide (x∈highSites)) := by
  apply distinctRows_of_nodup
  apply filtered_image_distinct ps fn _ distinct
  intro x hx y hy eq keep
  obtain ⟨q,hit⟩ := high_has_pair _ (of_decide_eq_true keep)
  exact linear x hx y hy q hit (eq ▸ hit)

end E19Seven
end

/- Source module EightBaseCoverage -/
section
namespace Erdos19.EightExtend

open E19Seven

def sixBases : List (List Nat) :=
  cores.flatMap fun core =>
    (privateChoices (degrees core)).filterMap fun counts =>
      let occupied := baseSites core counts
      if occupied.length≤13 ∧ spentCost core counts+4≤23 then
        some (occupied++List.replicate (13-occupied.length) 0)
      else none

private theorem zero_part (xs : List Nat) :
    (xs.filter fun x => !(x != 0))=List.replicate (xs.count 0) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases zero : x=0
    · subst x
      simp [List.count_cons,ih,List.replicate_succ]
    · simp [List.count_cons,zero,ih]

private theorem padded_base (points : List Nat) (old : Nat → Nat) (base : List Nat)
    (size : points.length=13) (nonzero : base.Perm (occupiedBase points old)) :
    (points.map old).Perm (base++List.replicate (13-base.length) 0) := by
  let all:=points.map old
  have split := partition_filter all (fun x => x!=0)
  rw [zero_part] at split
  change all.Perm (occupiedBase points old++List.replicate (all.count 0) 0) at split
  have count := split.length_eq
  have b := nonzero.length_eq
  have a : all.length=13 := by simpa [all] using size
  simp only [List.length_append,List.length_replicate] at count
  have zeros : all.count 0=13-base.length := by omega
  rw [zeros] at split
  exact split.trans (nonzero.symm.append (List.Perm.refl _))

/-- Recover the exact six-clique seed, including its physical incidence multiset and cost. -/
theorem registered_six_seed (points : List Nat) (inc : Nat → Nat → Bool)
    (seventh eighth : Nat → Bool) (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<6 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (early : ∀ i : Fin 6,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (s7 : 3≤points.countP seventh ∧ points.countP seventh≤5)
    (s8 : 3≤points.countP eighth ∧ points.countP eighth≤5)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP seventh)+
      cost (points.countP eighth)≤23) :
    ∃ core counts,core∈cores ∧ counts∈privateChoices (degrees core) ∧
      (baseSites core counts).length≤13 ∧ spentCost core counts+4≤23 ∧
      (baseSites core counts).Perm (occupiedBase points (signature inc)) ∧
      spentCost core counts=((earlierSizes points inc).map cost).sum := by
  let old:=signature inc
  let occupied:=occupiedBase points old
  let low:=occupied.filter (fun x => !(decide (x∈highSites)))
  let counts:=multiplicities low
  obtain ⟨core,found,types⟩ := geometric_six_clique points inc (Nat.le_of_eq thirteen) meet linear
  have separate : ∀ x∈points,∀ y∈points,∀ q,q∈pairCells (old x) → q∈pairCells (old y) → x=y := by
    intro x hx y hy q xhit yhit
    have range := List.mem_range.mp (geometric_pair_range (signature_range inc x) xhit)
    have pairBound : ∀ j : Fin 15,(linePairs[j.val]!).1<(linePairs[j.val]!).2 ∧
        (linePairs[j.val]!).2<6 := by decide +kernel
    obtain ⟨lt,hi⟩ := pairBound ⟨q,range⟩
    obtain ⟨xi,xj⟩ := (signature_pair inc x q range).mp xhit
    obtain ⟨yi,yj⟩ := (signature_pair inc y q range).mp yhit
    exact linear _ _ lt hi x hx y hy xi xj yi yj
  have high : core.Perm (occupied.filter (fun x => decide (x∈highSites))) := by
    rw [occupied_high,←intersection_multiset points old distinct separate]
    exact types
  have bounded : ∀ x∈occupied,x≠0 ∧ x<64 := by
    intro x hx
    obtain ⟨mem,nz⟩ := List.mem_filter.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨by simpa using nz,signature_range inc v⟩
  have reduced : (baseSites core counts).Perm occupied := base_recovers occupied core bounded high
  have priv := private_choices_complete (fits_from_geometry core low points inc reduced early)
  have costEq := measured_costs core low points inc reduced
  have sc := last_cost_min _ s7.1 s7.2
  have ec := last_cost_min _ s8.1 s8.2
  have reserve : spentCost core counts+4≤23 := by
    change spentCost core (multiplicities low)+4≤23
    omega
  have countLe : (baseSites core counts).length≤13 := by
    rw [reduced.length_eq]
    have h:= List.length_filter_le (fun x : Nat => x!=0) (points.map old)
    simpa [occupied,occupiedBase,thirteen] using h
  exact ⟨core,counts,found,priv,countLe,reserve,reduced,costEq⟩

/-- Any eight-line registered geometry after choosing a six-clique enters
the two-step marking search over the exact list of viable six-line bases. -/
theorem registered_eight_extensions (points : List Nat) (inc : Nat → Nat → Bool)
    (seventh eighth : Nat → Bool) (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<6 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (early : ∀ i : Fin 6,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (s7 : 3≤points.countP seventh ∧ points.countP seventh≤5)
    (s8 : 3≤points.countP eighth ∧ points.countP eighth≤5)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP seventh)+
      cost (points.countP eighth)≤23) :
    ∃ base∈sixBases, ∃ mid∈markings 64 base, ∃ last∈markings 128 mid,
      (points.map fun p => promote (promote (signature inc p) 64 (seventh p)) 128 (eighth p)).Perm last := by
  let old:=signature inc
  obtain ⟨core,counts,found,priv,countLe,reserve,reduced,_⟩:=
    registered_six_seed points inc seventh eighth distinct thirteen meet linear early s7 s8 budget
  let base:=(baseSites core counts)++List.replicate (13-(baseSites core counts).length) 0
  have enumerate : base∈sixBases := by
    apply List.mem_flatMap.mpr
    refine ⟨core,found,List.mem_filterMap.mpr ⟨counts,priv,?_⟩⟩
    simp [countLe,reserve,base]
  obtain ⟨mid,hm,last,hl,aligned⟩:=two_line_extension_coverage points old seventh eighth base
    (padded_base points old _ thirteen reduced)
  exact ⟨base,enumerate,mid,hm,last,hl,aligned⟩

end Erdos19.EightExtend
end

/- Source module EightCatalogue -/
section
namespace Erdos19.EightSearch

def catalogue : Array (List Nat) := #[
  [7,25,42,52,193,769,3084,5138],
  [7,25,42,52,193,769,3105,5132],
  [7,25,42,52,193,770,3090,5132],
  [7,25,42,52,193,770,3090,5153],
  [7,25,42,52,193,800,3084,5138],
  [7,25,42,52,193,800,3105,5132],
  [7,25,42,52,193,832,3084,5138],
  [7,25,42,52,193,832,3105,5132],
  [7,25,42,52,193,1792,2124,4178],
  [7,25,42,52,193,1792,2124,6162],
  [7,25,42,52,193,1792,2124,6177],
  [7,25,42,52,193,1792,2316,4370],
  [7,25,42,52,193,1792,2316,6162],
  [7,25,42,52,193,1792,2316,6177],
  [7,25,42,52,193,1792,2337,4364],
  [7,25,42,52,193,1792,2337,6156],
  [7,25,42,52,448,1600,2124,4178],
  [7,25,42,52,448,1600,2124,6162],
  [7,25,42,52,448,1600,2188,4242],
  [7,25,42,52,448,1600,2188,6162],
  [7,25,42,52,448,588,3584,4178],
  [7,25,42,52,448,3584,4172,4242],
  [7,25,42,52,448,3584,4172,4626],
  [7,25,42,52,76,82,385,7680],
  [7,25,42,52,76,82,385,7681],
  [7,25,42,52,76,82,385,7682],
  [7,25,42,52,76,82,385,7712],
  [7,25,42,52,76,82,385,7808],
  [7,25,42,52,76,82,386,7680],
  [7,25,42,52,76,82,386,7681],
  [7,25,42,52,76,82,386,7682],
  [7,25,42,52,76,82,386,7684],
  [7,25,42,52,76,82,386,7808],
  [7,25,42,52,76,82,896,7169],
  [7,25,42,52,76,82,896,7170],
  [7,25,42,52,76,82,896,7296],
  [7,25,42,52,76,82,896,7201],
  [7,25,42,52,76,82,896,7297],
  [7,25,42,52,76,82,896,7298],
  [7,25,42,52,76,82,417,7680],
  [7,25,42,52,76,82,897,7169],
  [7,25,42,52,76,82,897,7170],
  [7,25,42,52,76,82,897,7200],
  [7,25,42,52,76,82,897,7296],
  [7,25,42,52,76,82,898,7170],
  [7,25,42,52,76,82,898,7172],
  [7,25,42,52,76,82,898,7296],
  [7,25,42,52,76,146,1792,6241],
  [7,25,42,52,76,146,353,7680],
  [7,25,42,52,76,385,1537,6226],
  [7,25,42,52,76,385,1537,6241],
  [7,25,42,52,76,385,1538,6226],
  [7,25,42,52,76,385,1568,6226],
  [7,25,42,52,76,385,1568,6241],
  [7,25,42,52,76,385,1600,6226],
  [7,25,42,52,76,385,1600,6241],
  [7,25,42,52,76,385,1664,6226],
  [7,25,42,52,76,385,1664,6241],
  [7,25,42,52,76,385,3584,4178],
  [7,25,42,52,76,385,3584,4193],
  [7,25,42,52,76,385,3584,4306],
  [7,25,42,52,76,385,3584,4690],
  [7,25,42,52,76,385,3584,4705],
  [7,25,42,52,76,210,385,7680],
  [7,25,42,52,76,385,594,7169],
  [7,25,42,52,76,385,594,7170],
  [7,25,42,52,76,385,594,7172],
  [7,25,42,52,76,385,594,7200],
  [7,25,42,52,76,385,594,7232],
  [7,25,42,52,76,385,594,7296],
  [7,25,42,52,76,385,594,7680],
  [7,25,42,52,76,385,609,7169],
  [7,25,42,52,76,385,609,7170],
  [7,25,42,52,76,385,609,7172],
  [7,25,42,52,76,385,609,7200],
  [7,25,42,52,76,385,609,7232],
  [7,25,42,52,76,385,609,7296],
  [7,25,42,52,76,385,609,7680],
  [7,25,42,52,76,388,1537,6226],
  [7,25,42,52,76,388,1537,6241],
  [7,25,42,52,76,388,1540,6226],
  [7,25,42,52,76,388,1544,6226],
  [7,25,42,52,76,388,1600,6226],
  [7,25,42,52,76,388,1664,6226],
  [7,25,42,52,76,388,3584,4178],
  [7,25,42,52,76,388,3584,4306],
  [7,25,42,52,76,388,3584,4690],
  [7,25,42,52,76,210,388,7680],
  [7,25,42,52,76,388,594,7169],
  [7,25,42,52,76,388,594,7170],
  [7,25,42,52,76,388,594,7172],
  [7,25,42,52,76,388,594,7176],
  [7,25,42,52,76,388,594,7232],
  [7,25,42,52,76,388,594,7296],
  [7,25,42,52,76,388,594,7680],
  [7,25,42,52,76,448,1600,6226],
  [7,25,42,52,76,448,1664,6226],
  [7,25,42,52,76,448,3584,4178],
  [7,25,42,52,76,448,3584,4690],
  [7,25,42,52,76,448,594,7169],
  [7,25,42,52,76,448,594,7170],
  [7,25,42,52,76,448,594,7172],
  [7,25,42,52,76,448,594,7232],
  [7,25,42,52,76,448,594,7296],
  [7,25,42,52,76,448,594,7680],
  [7,25,42,52,76,896,3200,4178],
  [7,25,42,52,76,896,3200,4306],
  [7,25,42,52,76,896,3200,4434],
  [7,25,42,52,76,210,896,7169],
  [7,25,42,52,76,210,896,7170],
  [7,25,42,52,76,210,896,7172],
  [7,25,42,52,76,210,896,7232],
  [7,25,42,52,76,210,896,7296],
  [7,25,42,52,76,210,896,7424],
  [7,25,42,52,76,896,1106,6177],
  [7,25,42,52,76,896,1106,6209],
  [7,25,42,52,76,896,1106,6273],
  [7,25,42,52,76,896,1106,6274],
  [7,25,42,52,76,896,1106,6276],
  [7,25,42,52,76,896,1106,6336],
  [7,25,42,52,76,896,1106,7169],
  [7,25,42,52,76,896,1106,7172],
  [7,25,42,52,76,896,1106,7296],
  [7,25,42,52,76,896,3090,5153],
  [7,25,42,52,76,97,146,7936],
  [7,25,42,76,97,146,1792,6196],
  [7,25,42,76,97,146,308,7680],
  [7,25,42,76,146,1792,2145,4148],
  [7,25,42,76,176,1792,2130,4193],
  [7,25,42,76,385,1537,2100,4178],
  [7,25,42,76,385,1537,2100,4193],
  [7,25,42,76,385,1538,2100,4178],
  [7,25,42,76,385,1538,2130,4193],
  [7,25,42,76,385,1544,2100,4178],
  [7,25,42,76,385,1544,2100,4193],
  [7,25,42,76,385,1552,2100,4178],
  [7,25,42,76,385,1552,2145,4148],
  [7,25,42,76,385,1568,2100,4193],
  [7,25,42,76,385,1568,2130,4148],
  [7,25,42,76,385,1568,2130,4193],
  [7,25,42,76,385,1664,2100,4178],
  [7,25,42,76,385,1664,2100,4193],
  [7,25,42,76,180,385,3584,4178],
  [7,25,42,76,180,385,3584,4193],
  [7,25,42,76,385,564,3584,4178],
  [7,25,42,76,385,564,3584,4193],
  [7,25,42,76,385,609,3584,4148],
  [7,25,42,76,392,1544,2100,4178],
  [7,25,42,76,392,1552,2100,4178],
  [7,25,42,76,392,1552,2145,4148],
  [7,25,42,76,392,1664,2100,4178],
  [7,25,42,76,180,392,3584,4178],
  [7,25,42,76,392,564,3584,4178],
  [7,25,42,76,400,1552,2100,4178],
  [7,25,42,76,400,1552,2145,4148],
  [7,25,42,76,400,1568,2130,4148],
  [7,25,42,76,400,1568,2130,4193],
  [7,25,42,76,400,1664,2100,4178],
  [7,25,42,76,400,1664,2145,4148],
  [7,25,42,76,225,400,3584,4148],
  [7,25,42,76,400,564,3584,4178],
  [7,25,42,76,400,564,3584,4193],
  [7,25,42,76,400,609,3584,4148],
  [7,25,42,76,180,896,3200,4178],
  [7,25,42,76,308,896,3200,4178],
  [7,25,42,193,769,1356,3073,4116],
  [7,25,42,193,769,1362,3073,4164],
  [7,25,42,193,769,1426,3073,4164],
  [7,25,42,193,769,1420,3073,4416],
  [7,25,42,193,769,1428,3073,4416],
  [7,25,42,193,769,1684,3073,4416],
  [7,25,42,193,770,1356,3073,4353],
  [7,25,42,193,770,1364,3073,4353],
  [7,25,42,193,770,3073,4353,5202],
  [7,25,42,193,770,3073,4353,5204],
  [7,25,42,52,97,385,1537,6145],
  [7,25,42,84,97,385,1537,6145],
  [7,25,42,97,140,385,1537,6145],
  [7,25,42,97,148,385,1537,6145],
  [7,25,42,97,385,642,1537,6145],
  [7,25,42,97,385,644,1537,6145],
  [7,25,42,97,385,1537,2688,6145],
  [7,25,42,97,180,385,1537,6145],
  [7,25,42,97,212,385,1537,6145],
  [7,25,42,97,385,652,1537,6145],
  [7,25,42,97,385,660,1537,6145],
  [7,25,42,97,385,1537,2690,6145],
  [7,25,42,97,385,1537,2692,6145],
  [7,25,42,97,385,692,1537,6145],
  [7,25,42,97,385,724,1537,6145],
  [7,25,42,97,385,1537,2700,6145],
  [7,25,42,97,385,1537,2708,6145],
  [7,25,97,170,212,385,1537,6145],
  [7,25,97,170,340,385,1537,6145],
  [7,25,97,170,385,564,1537,6145],
  [7,25,97,170,385,596,1537,6145],
  [7,25,97,170,385,1537,2572,6145],
  [7,25,97,170,385,1537,2580,6145],
  [7,25,97,172,210,385,3584,4106],
  [7,25,97,172,340,385,3584,4106],
  [7,25,97,170,212,385,3584,4610],
  [7,25,97,170,338,385,3584,4610],
  [7,25,97,172,340,385,3584,4610],
  [7,25,42,52,76,97,896,7168],
  [7,25,42,52,97,204,896,7168],
  [7,25,42,52,97,896,1228,7168],
  [7,25,42,97,180,332,896,7168],
  [7,25,42,97,180,896,1100,7168],
  [7,25,97,170,212,896,1153,7168],
  [7,25,97,170,896,1076,1153,7168],
  [7,25,44,98,385,1537,2698,6145],
  [7,25,44,98,385,1537,2706,6145],
  [7,25,44,98,385,1537,2708,6145],
  [7,25,98,138,385,1537,2708,6145],
  [7,25,98,138,385,1537,2834,6145],
  [7,25,98,138,385,1537,2836,6145],
  [7,25,98,140,385,1537,2706,6145],
  [7,25,98,140,385,1537,2834,6145],
  [7,25,98,140,385,1537,2836,6145],
  [7,25,98,168,385,1537,2706,6145],
  [7,25,98,168,385,1537,2708,6145],
  [7,25,98,168,385,1537,2834,6145],
  [7,25,98,168,385,1537,2836,6145],
  [7,25,98,385,648,1537,2834,6145],
  [7,25,98,385,648,1537,2836,6145],
  [7,25,98,385,648,1537,3346,6145],
  [7,25,98,385,648,1537,3348,6145],
  [7,25,98,385,650,788,1537,6145],
  [7,25,98,385,650,1298,1537,6145],
  [7,25,98,385,652,1300,1537,6145],
  [7,25,98,385,1537,2696,3344,6145],
  [7,25,98,385,650,788,1537,6152],
  [7,25,98,385,650,1292,1537,6152],
  [7,25,98,385,652,786,1537,6152],
  [7,25,98,385,652,1300,1537,6152],
  [7,25,98,385,545,1538,2220,6145],
  [7,25,98,385,1538,2186,2324,6145],
  [7,25,98,385,1538,2186,4370,6145],
  [7,25,98,385,1538,2188,4372,6145]
]

theorem catalogue_size : catalogue.size=239 := by decide +kernel

end Erdos19.EightSearch
end

/- Source module EightBundle -/
section
namespace Erdos19.EightSearch

structure Bundle where
  core : List Nat
  counts : List Nat
  tags : List Nat

def Bundle.good (b : Bundle) : Bool := witnessed catalogue (eightForms b.core b.counts) b.tags

def Bundle.key (b : Bundle) := (b.core,b.counts)

def viableBases : List (List Nat × List Nat) :=
  E19Seven.cores.flatMap fun core =>
    (E19Seven.privateChoices (E19Seven.degrees core)).filterMap fun counts =>
      if (E19Seven.baseSites core counts).length≤13 ∧ E19Seven.spentCost core counts+4≤23
      then some (core,counts) else none

theorem represented_in_checked_bundle (b : Bundle) (checked : b.good=true)
    (form : List Nat) (present : form∈eightForms b.core b.counts) :
    ∃ idx masks order, catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm form := by
  obtain ⟨tag,_,ok⟩:=all_witnesses_sound catalogue _ _ checked form present
  obtain ⟨masks,order,source,perm,aligned⟩:=witness_sound ok
  exact ⟨tag%256,masks,order,source,perm,aligned⟩

end Erdos19.EightSearch
end

/- Source module EightRegisteredForms -/
section
namespace Erdos19.EightSearch
open E19Seven
open EightExtend

def sevenMask (inc : Nat → Nat → Bool) (p : Nat) := promote (signature inc p) 64 (inc 6 p)
def eightMask (inc : Nat → Nat → Bool) (p : Nat) := promote (sevenMask inc p) 128 (inc 7 p)

private theorem seven_bit_table : ∀ n : Fin 64,∀ a : Bool,∀ i : Fin 7,
    (promote n.val 64 a).testBit i.val=(if i.val<6 then n.val.testBit i.val else a) := by decide +kernel

private theorem eight_bit_table : ∀ n : Fin 128,∀ a : Bool,∀ i : Fin 8,
    (promote n.val 128 a).testBit i.val=(if i.val<7 then n.val.testBit i.val else a) := by decide +kernel

theorem sevenMask_range (inc : Nat → Nat → Bool) (p : Nat) : sevenMask inc p<128 := by
  have small:=signature_range inc p
  cases h : inc 6 p <;> simp [sevenMask,promote,h] <;> omega

theorem sevenMask_bit (inc : Nat → Nat → Bool) (p i : Nat) (small : i<7) :
    (sevenMask inc p).testBit i=inc i p := by
  have t:=seven_bit_table ⟨_,signature_range inc p⟩ (inc 6 p) ⟨i,small⟩
  by_cases low : i<6
  · simpa only [sevenMask,if_pos low,signature_bit inc p i low] using t
  · have last : i=6 := by omega
    subst i
    exact t

theorem eightMask_bit (inc : Nat → Nat → Bool) (p i : Nat) (small : i<8) :
    (eightMask inc p).testBit i=inc i p := by
  have t:=eight_bit_table ⟨_,sevenMask_range inc p⟩ (inc 7 p) ⟨i,small⟩
  by_cases low : i<7
  · simpa only [eightMask,if_pos low,sevenMask_bit inc p i low] using t
  · have last : i=7 := by omega
    subst i
    exact t

private theorem intersecting_old_bit (points : List Nat) (inc : Nat → Nat → Bool)
    (n : Nat) (sig : Nat → Nat) (bound : ∀p,sig p<2^n)
    (bits : ∀ p i,i<n → (sig p).testBit i=inc i p)
    (uniq : ∀ i,i<n → ∀ p∈points,∀ q∈points,
      inc i p=true → inc n p=true → inc i q=true → inc n q=true → p=q)
    (p : Nat) (hp : p∈points) (q : Nat) (hq : q∈points) (different : p≠q)
    (op : inc n p=true) (oq : inc n q=true) : sig p &&& sig q=0 := by
  by_contra nz
  obtain ⟨i,both⟩:=Nat.exists_testBit_of_ne_zero nz
  rw [Nat.testBit_and,Bool.and_eq_true] at both
  have low : i<n := by
    by_contra large
    have le : 2^n≤(2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
    have small : sig p<2^i := Nat.lt_of_lt_of_le (bound _) le
    have zero := Nat.testBit_lt_two_pow small
    rw [zero] at both
    cases both.1
  exact different (uniq i low p hp q hq ((bits p i low) ▸ both.1) op ((bits q i low) ▸ both.2) oq)

theorem covered_columns (points : List Nat) (inc : Nat → Nat → Bool)
    (full : ∀ p∈points,∃ i,i<8 ∧ inc i p=true) :
    occupied points (eightMask inc)=points.map (eightMask inc) := by
  unfold occupied
  apply List.filter_eq_self.mpr
  intro m hm
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
  obtain ⟨i,small,hit⟩:=full p hp
  have nonzero : eightMask inc p≠0 := by
    intro zero
    have bit := eightMask_bit inc p i small
    rw [zero,hit] at bit
    simpa using bit
  simpa using nonzero

/-- The physical point columns of any full-support linear thirteen-point
eight-row geometry with a labelled six-clique and loss at most 23 occur
in the finite enumerator. No catalog assumption occurs among the inputs. -/
theorem registered_eight_forms (points : List Nat) (inc : Nat → Nat → Bool)
    (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<8 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (full : ∀ p∈points,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP (inc 6))+
      cost (points.countP (inc 7))≤23) :
    ∃ core counts, (core,counts)∈viableBases ∧ ∃ form∈eightForms core counts,
      form.Perm (points.map (eightMask inc)) := by
  have s7:=sizes ⟨6,by decide⟩
  have s8:=sizes ⟨7,by decide⟩
  obtain ⟨core,counts,coreMem,countsMem,baseBound,reserve,reduced,measured⟩:=
    registered_six_seed points inc (inc 6) (inc 7) distinct thirteen meet
      (fun i j lt hi => linear i j lt (by omega))
      (fun i => sizes ⟨i.val,by have h:=i.isLt; omega⟩) s7 s8 budget
  have viable : (core,counts)∈viableBases := by
    apply List.mem_flatMap.mpr
    exact ⟨core,coreMem,List.mem_filterMap.mpr ⟨counts,countsMem,by simp [baseBound,reserve]⟩⟩
  have lin6 := intersecting_old_bit points inc 6 (signature inc) (signature_range inc)
    (signature_bit inc) (fun i h => linear i 6 h (by decide))
  have lin7 := intersecting_old_bit points inc 7 (sevenMask inc) (sevenMask_range inc)
    (sevenMask_bit inc) (fun i h => linear i 7 h (by decide))
  have size7 : (occupied points (sevenMask inc)).length≤13 := by
    have h:=List.length_filter_le (fun m : Nat => m!=0) (points.map (sevenMask inc))
    simpa only [occupied,List.length_map,thirteen] using h
  have minimum:=last_cost_min _ s8.1 s8.2
  have cap7 : spentCost core counts+cost (points.countP (inc 6))+2≤23 := by omega
  obtain ⟨mid,step7,aligned7⟩:=visit_observed_row 64 (spentCost core counts) false points
    (baseSites core counts) (signature inc) (inc 6) (by decide) distinct reduced lin6
    s7.1 s7.2 size7 cap7 (Or.inl rfl)
  have cover:=covered_columns points inc full
  have size8 : (occupied points (eightMask inc)).length=13 := by
    rw [cover,List.length_map,thirteen]
  obtain ⟨form,step8,aligned8⟩:=visit_observed_row 128
    (spentCost core counts+cost (points.countP (inc 6))) true points mid (sevenMask inc) (inc 7)
    (by decide) distinct aligned7 lin7 s8.1 s8.2 (Nat.le_of_eq size8)
    (by simp only [if_true,Nat.add_zero]; omega) (Or.inr size8)
  refine ⟨core,counts,viable,form,?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨_,step7,List.mem_map.mpr ⟨_,step8,rfl⟩⟩
  · change form.Perm (occupied points (eightMask inc)) at aligned8
    rwa [cover] at aligned8

end Erdos19.EightSearch
end

/- Source module EightCompactDictionary -/
section
namespace Erdos19.EightSearch.Compact

/-- Normalized incidence columns and the catalogue row orders that realize them. -/
def entries : Array (Nat × Nat) := #[
  (0x0101010101020c32546898a4c2,0x8b9777c),
  (0x0101010101020c32586494a8c2,0x999777c),
  (0x0101010101020c34526898a2c4,0x539777c),
  (0x0101010101020c34586292a8c4,0x5a9777c),
  (0x0101010101020c38526494a2c8,0x53b377c),
  (0x0101010101020c38546292a4c8,0x5ab377c),
  (0x0101010102020c30546898a4c2,0x5397717),
  (0x0101010102020c30586494a8c2,0x53b3717),
  (0x0101010102020c32546898a4c2,0x5397727),
  (0x0101010102020c32586494a8c2,0x5a97727),
  (0x0101010102020c34526898a2c4,0x8b97727),
  (0x0101010102020c34586292a8c4,0x9997727),
  (0x0101010102020c38526494a2c8,0x8bb3727),
  (0x0101010102020c38546292a4c8,0x99b3727),
  (0x01010101020214284c7098a4c2,0x5477717),
  (0x010101010202142858648cb0c2,0x21477717),
  (0x01010101020218244c7094a8c2,0x54af717),
  (0x010101010202182454688cb0c2,0x214af717),
  (0x0101010102030c30546898a4c2,0x539771b),
  (0x0101010102030c30586494a8c2,0x53b371b),
  (0x01010101020314284c7098a4c2,0x547771b),
  (0x010101010203142858648cb0c2,0x2147771b),
  (0x01010101020318244c7094a8c2,0x54af71b),
  (0x010101010203182454688cb0c2,0x214af71b),
  (0x0101010102080c32546898a4c2,0x99d2f30),
  (0x0101010102080c32586494a8c2,0x8bd2f30),
  (0x0101010102080c34526898a2c4,0xd1d2f30),
  (0x0101010102080c34586292a8c4,0xcad2f30),
  (0x0101010102080c38526494a2c8,0x53d2f30),
  (0x0101010102080c38546292a4c8,0x5ad2f30),
  (0x01010101020c2230546898a4c2,0x6c6b73f),
  (0x01010101020c2230586494a8c2,0x6c4f73f),
  (0x01010101020c3254688098a4c2,0xc5072f7e),
  (0x01010101020c3258648094a8c2,0xc4272f7e),
  (0x01010101020c3452688098a2c4,0xc0a8ef7e),
  (0x01010101020c3458628092a8c4,0xc118ef7e),
  (0x01010101020c3852648094a2c8,0xc0a72f7e),
  (0x01010101020c3854628092a4c8,0xc1172f7e),
  (0x01010101021422284c7098a4c2,0x22a8f73f),
  (0x010101010214222858648cb0c2,0x6a8f73f),
  (0x01010101021822244c7094a8c2,0x22a7373f),
  (0x010101010218222454688cb0c2,0x6a7373f),
  (0x010101011010222c444a8688f0,0xae2e71c),
  (0x010101011010222c444a8689f0,0xae2e71d),
  (0x010101011010222c4648848af0,0x42e2e71c),
  (0x010101011010242a424c8688f0,0x1562e71c),
  (0x010101011010242a424c8689f0,0x1562e71d),
  (0x010101011010242a4648828cf0,0xa162e71c),
  (0x0101010110102628424c848af0,0x5462e71c),
  (0x0101010110102628444a828cf0,0xae8cf1c),
  (0x010101011011222c444a8688f0,0xae2e720),
  (0x010101011011222c4648848af0,0x42e2e720),
  (0x010101011011242a424c8688f0,0x1562e720),
  (0x010101011011242a4648828cf0,0xa162e720),
  (0x0101010110112628424c848af0,0x5462e720),
  (0x0101010110112628444a828cf0,0xae8cf20),
  (0x010101011018222c444a8688f0,0x81ea5757),
  (0x010101011018222c4648848af0,0x11ea5757),
  (0x010101011018242a424c8688f0,0x8c6a5757),
  (0x010101011018242a4648828cf0,0x11ea8f57),
  (0x0101010110182628424c848af0,0xe6a5757),
  (0x0101010110182628444a828cf0,0x626a5757),
  (0x0101010202020c30546898a4c0,0x8b977cb),
  (0x0101010202020c30546898a4c2,0x5397e21),
  (0x0101010202020c30586494a8c0,0x8bb37cb),
  (0x0101010202020c30586494a8c2,0x53b3e21),
  (0x0101010202020c31546898a4c2,0x539772a),
  (0x0101010202020c31586494a8c2,0x5a9772a),
  (0x0101010202020c32546898a4c1,0x4c19772a),
  (0x0101010202020c32546898a4c2,0x5397e24),
  (0x0101010202020c32586494a8c1,0x4c89772a),
  (0x0101010202020c32586494a8c2,0x5a97e24),
  (0x0101010202020c34506898a0c4,0x53977cb),
  (0x0101010202020c34516898a2c4,0x8b9772a),
  (0x0101010202020c34526898a1c4,0x4199772a),
  (0x0101010202020c34526898a2c4,0x8b97e24),
  (0x0101010202020c34586090a8c4,0x5a977cb),
  (0x0101010202020c34586192a8c4,0x999772a),
  (0x0101010202020c34586291a8c4,0x40b9772a),
  (0x0101010202020c34586292a8c4,0x9997e24),
  (0x0101010202020c38506494a0c8,0x53b37cb),
  (0x0101010202020c38516494a2c8,0x8bb372a),
  (0x0101010202020c38526494a1c8,0x419b372a),
  (0x0101010202020c38526494a2c8,0x8bb3e24),
  (0x0101010202020c38546090a4c8,0x5ab37cb),
  (0x0101010202020c38546192a4c8,0x99b372a),
  (0x0101010202020c38546291a4c8,0x40bb372a),
  (0x0101010202020c38546292a4c8,0x99b3e24),
  (0x01010102020214284c7098a4c0,0x8c777cb),
  (0x01010102020214284c7098a4c2,0x5477e21),
  (0x010101020202142858648cb0c0,0x8d737cb),
  (0x010101020202142858648cb0c2,0x21477e21),
  (0x010101020202142c487098a0c4,0x54777cb),
  (0x010101020202142c586088b0c4,0x5c577cb),
  (0x010101020202143848648ca0d0,0x55737cb),
  (0x01010102020214384c6088a4d0,0x5d537cb),
  (0x01010102020218244c7094a8c0,0x8caf7cb),
  (0x01010102020218244c7094a8c2,0x54afe21),
  (0x010101020202182454688cb0c0,0x8d8f7cb),
  (0x010101020202182454688cb0c2,0x214afe21),
  (0x010101020202182c447094a0c8,0x54af7cb),
  (0x010101020202182c546084b0c8,0x5cab7cb),
  (0x010101020202183444688ca0d0,0x558f7cb),
  (0x01010102020218344c6084a8d0,0x5d8b7cb),
  (0x0101010202021c24487090a8c4,0x62777cb),
  (0x0101010202021c24506888b0c4,0x63577cb),
  (0x0101010202021c28447090a4c8,0x62af7cb),
  (0x0101010202021c28506484b0c8,0x63ab7cb),
  (0x0101010202021c30446888a4d0,0x654f7cb),
  (0x0101010202021c30486484a8d0,0x656b7cb),
  (0x010101020202243848548c90e0,0x6a737cb),
  (0x01010102020224384c508894e0,0x6b537cb),
  (0x010101020202283444588c90e0,0x6a8f7cb),
  (0x01010102020228344c508498e0,0x6b8b7cb),
  (0x0101010202022c3044588894e0,0x6c4f7cb),
  (0x0101010202022c3048548498e0,0x6c6b7cb),
  (0x0101010202030c30546898a4c2,0x539772b),
  (0x0101010202030c30586494a8c2,0x53b372b),
  (0x01010102020314284c7098a4c2,0x547772b),
  (0x010101020203142858648cb0c2,0x2147772b),
  (0x01010102020318244c7094a8c2,0x54af72b),
  (0x010101020203182454688cb0c2,0x214af72b),
  (0x0101010202080c32546898a4c2,0x5ad3d72),
  (0x0101010202080c32586494a8c2,0x53d3d72),
  (0x0101010202080c34526898a2c4,0xcad3d72),
  (0x0101010202080c34586292a8c4,0xd1d3d72),
  (0x0101010202080c38526494a2c8,0x8bd3d72),
  (0x0101010202080c38546292a4c8,0x99d3d72),
  (0x01010102020c2030546898a4c2,0x7c6ae3a),
  (0x01010102020c2030586494a8c2,0x7c4ee3a),
  (0x01010102020c2130546898a4c2,0x746af46),
  (0x01010102020c2130586494a8c2,0x744ef46),
  (0x01010102020c2230546898a4c2,0x746bd78),
  (0x01010102020c2230586494a8c2,0x744fd78),
  (0x01010102020c3054688098a4c2,0xf016ae61),
  (0x01010102020c3054688198a4c2,0xd016af68),
  (0x01010102020c3054688298a4c0,0xb022f7cc),
  (0x01010102020c3058648094a8c2,0xf014ee61),
  (0x01010102020c3058648194a8c2,0xd014ef68),
  (0x01010102020c3058648294a8c0,0xb02677cc),
  (0x01010102020c3254688098a4c2,0xd084fd73),
  (0x01010102020c3258648094a8c2,0xd014fd73),
  (0x01010102020c3450688298a0c4,0xa222f7cc),
  (0x01010102020c3452688098a2c4,0xc216bd73),
  (0x01010102020c3458608290a8c4,0xa142f7cc),
  (0x01010102020c3458628092a8c4,0xc0c6bd73),
  (0x01010102020c3850648294a0c8,0xa22677cc),
  (0x01010102020c3852648094a2c8,0xc214fd73),
  (0x01010102020c3854608290a4c8,0xa14677cc),
  (0x01010102020c3854628092a4c8,0xc0c4fd73),
  (0x01010102021420284c7098a4c2,0x23a8ee3a),
  (0x010101020214202858648cb0c2,0x7a8ee3a),
  (0x01010102021421284c7098a4c2,0x2328ef46),
  (0x010101020214212858648cb0c2,0x728ef46),
  (0x01010102021422284c7098a4c2,0x2328fd78),
  (0x010101020214222858648cb0c2,0x728fd78),
  (0x010101020214284c708098a4c2,0xf032ae61),
  (0x010101020214284c708198a4c2,0xd032af68),
  (0x010101020214284c708298a4c0,0xb014f7cc),
  (0x010101020214285864808cb0c2,0xf022ee61),
  (0x010101020214285864818cb0c2,0xd022ef68),
  (0x010101020214285864828cb0c0,0xb03477cc),
  (0x0101010202142c48708298a0c4,0xa214f7cc),
  (0x0101010202142c58608288b0c4,0xa118f7cc),
  (0x010101020214384864828ca0d0,0xa23477cc),
  (0x010101020214384c608288a4d0,0xa13877cc),
  (0x01010102021820244c7094a8c2,0x23a72e3a),
  (0x010101020218202454688cb0c2,0x7a72e3a),
  (0x01010102021821244c7094a8c2,0x23272f46),
  (0x010101020218212454688cb0c2,0x7272f46),
  (0x01010102021822244c7094a8c2,0x23273d78),
  (0x010101020218222454688cb0c2,0x7273d78),
  (0x010101020218244c708094a8c2,0xf0346e61),
  (0x010101020218244c708194a8c2,0xd0346f68),
  (0x010101020218244c708294a8c0,0xb016b7cc),
  (0x010101020218245468808cb0c2,0xf0266e61),
  (0x010101020218245468818cb0c2,0xd0266f68),
  (0x010101020218245468828cb0c0,0xb032b7cc),
  (0x0101010202182c44708294a0c8,0xa216b7cc),
  (0x0101010202182c54608284b0c8,0xa11737cc),
  (0x010101020218344468828ca0d0,0xa232b7cc),
  (0x010101020218344c608284a8d0,0xa13337cc),
  (0x01010102021c2448708290a8c4,0xa0c4f7cc),
  (0x01010102021c2450688288b0c4,0xa0a8f7cc),
  (0x01010102021c2844708290a4c8,0xa0c6b7cc),
  (0x01010102021c2850648284b0c8,0xa0a737cc),
  (0x01010102021c3044688288a4d0,0xa0b8b7cc),
  (0x01010102021c3048648284a8d0,0xa0b537cc),
  (0x010101020224384854828c90e0,0xa1c477cc),
  (0x010101020224384c50828894e0,0xa1a877cc),
  (0x010101020228344458828c90e0,0xa1c2b7cc),
  (0x010101020228344c50828498e0,0xa1a337cc),
  (0x01010102022c304458828894e0,0xa198b7cc),
  (0x01010102022c304854828498e0,0xa19537cc),
  (0x01010102030c2030546898a4c2,0x746af45),
  (0x01010102030c2030586494a8c2,0x744ef45),
  (0x01010102030c3054688098a4c2,0xd016af67),
  (0x01010102030c3054688298a4c0,0xb016b771),
  (0x01010102030c3058648094a8c2,0xd014ef67),
  (0x01010102030c3058648294a8c0,0xb014f771),
  (0x01010102030c3450688298a0c4,0xa216b771),
  (0x01010102030c3458608290a8c4,0xa0c6b771),
  (0x01010102030c3850648294a0c8,0xa214f771),
  (0x01010102030c3854608290a4c8,0xa0c4f771),
  (0x01010102031420284c7098a4c2,0x2328ef45),
  (0x010101020314202858648cb0c2,0x728ef45),
  (0x010101020314284c708098a4c2,0xd032af67),
  (0x010101020314284c708298a4c0,0xb032b771),
  (0x010101020314285864808cb0c2,0xd022ef67),
  (0x010101020314285864828cb0c0,0xb022f771),
  (0x0101010203142c48708298a0c4,0xa232b771),
  (0x0101010203142c58608288b0c4,0xa0b8b771),
  (0x010101020314384864828ca0d0,0xa222f771),
  (0x010101020314384c608288a4d0,0xa0a8f771),
  (0x01010102031820244c7094a8c2,0x23272f45),
  (0x010101020318202454688cb0c2,0x7272f45),
  (0x010101020318244c708094a8c2,0xd0346f67),
  (0x010101020318244c708294a8c0,0xb0347771),
  (0x010101020318245468808cb0c2,0xd0266f67),
  (0x010101020318245468828cb0c0,0xb0267771),
  (0x0101010203182c44708294a0c8,0xa2347771),
  (0x0101010203182c54608284b0c8,0xa0b53771),
  (0x010101020318344468828ca0d0,0xa2267771),
  (0x010101020318344c608284a8d0,0xa0a73771),
  (0x01010102031c2448708290a8c4,0xa1c2b771),
  (0x01010102031c2450688288b0c4,0xa198b771),
  (0x01010102031c2844708290a4c8,0xa1c47771),
  (0x01010102031c2850648284b0c8,0xa1953771),
  (0x01010102031c3044688288a4d0,0xa1a87771),
  (0x01010102031c3048648284a8d0,0xa1a33771),
  (0x010101020324384854828c90e0,0xa142f771),
  (0x010101020324384c50828894e0,0xa118f771),
  (0x010101020328344458828c90e0,0xa1467771),
  (0x010101020328344c50828498e0,0xa1173771),
  (0x01010102032c304458828894e0,0xa1387771),
  (0x01010102032c304854828498e0,0xa1333771),
  (0x0101010204080c32546898a4c2,0xcade57b),
  (0x0101010204080c32586494a8c2,0xd1de57b),
  (0x0101010204080c34526898a2c4,0x5ade57b),
  (0x0101010204080c34586292a8c4,0x53de57b),
  (0x0101010204080c38526494a2c8,0x5afa57b),
  (0x0101010204080c38546292a4c8,0x53fa57b),
  (0x0101010208080c32546898a4c2,0x99f2e2f),
  (0x0101010208080c32586494a8c2,0x8bf2e2f),
  (0x0101010208080c34526898a2c4,0xd1f2e2f),
  (0x0101010208080c34586292a8c4,0xcaf2e2f),
  (0x0101010208080c38526494a2c8,0x53f2e2f),
  (0x0101010208080c38546292a4c8,0x5af2e2f),
  (0x01010102080c3254688098a4c2,0xe42ce57f),
  (0x01010102080c3258648094a8c2,0xe50ce57f),
  (0x01010102080c3452688098a2c4,0xe0ace57f),
  (0x01010102080c3458628092a8c4,0xe11ce57f),
  (0x01010102080c3852648094a2c8,0xe88ce57f),
  (0x01010102080c3854628092a4c8,0xe81ce57f),
  (0x010101020c102230546898a4c2,0x774e509),
  (0x010101020c102230586494a8c2,0x2374e509),
  (0x010101020c202230546898a4c2,0x7c6ae3c),
  (0x010101020c202230586494a8c2,0x7c4ee3c),
  (0x010101020c223054688098a4c2,0xe630ae9f),
  (0x010101020c223058648094a8c2,0xe6342e9f),
  (0x010101020c304254688298a4c0,0xdc14e515),
  (0x010101020c304258648294a8c0,0xdc16a515),
  (0x010101020c324054688098a4c2,0xdc14e508),
  (0x010101020c324058648094a8c2,0xdc84e508),
  (0x010101020c325468808098a4c2,0xe5072e7d),
  (0x010101020c325864808094a8c2,0xe4272e7d),
  (0x010101020c344052688098a2c4,0xdca0e580),
  (0x010101020c344058628092a8c4,0xdd10e580),
  (0x010101020c344250688298a0c4,0x94b437ce),
  (0x010101020c344258608290a8c4,0x959437ce),
  (0x010101020c345268808098a2c4,0xe0a8ee7d),
  (0x010101020c345862808092a8c4,0xe118ee7d),
  (0x010101020c384052648094a2c8,0xdca62580),
  (0x010101020c384054628092a4c8,0xdd162580),
  (0x010101020c384250648294a0c8,0x94b0b7ce),
  (0x010101020c384254608290a4c8,0x9590b7ce),
  (0x010101020c385264808094a2c8,0xe0a72e7d),
  (0x010101020c385462808092a4c8,0xe1172e7d),
  (0x01010102101422284c7098a4c2,0x674ee8e),
  (0x010101021014222858648cb0c2,0x2274ee8e),
  (0x01010102101822244c7094a8c2,0x676ae8e),
  (0x010101021018222454688cb0c2,0x2276ae8e),
  (0x010101021418202c444a8688f0,0x6a73ec6),
  (0x010101021418202c4648848af0,0x22a73ec6),
  (0x0101010214182428424c848af0,0x21573ec7),
  (0x0101010214182428444a828cf0,0x5573ec7),
  (0x01010102142022284c7098a4c2,0x23a8ee3c),
  (0x010101021420222858648cb0c2,0x7a8ee3c),
  (0x010101021422284c708098a4c2,0xe606ae9f),
  (0x010101021422285864808cb0c2,0xe6262e9f),
  (0x010101021428424c708298a4c0,0xdc22e515),
  (0x010101021428425864828cb0c0,0xf822e515),
  (0x01010102142c4248708298a0c4,0x94a637ce),
  (0x01010102142c4258608288b0c4,0xb0a637ce),
  (0x010101021438424864828ca0d0,0x9486b7ce),
  (0x010101021438424c608288a4d0,0x9582b7ce),
  (0x01010102182022244c7094a8c2,0x23a72e3c),
  (0x010101021820222454688cb0c2,0x7a72e3c),
  (0x010101021822244c708094a8c2,0xe604ee9f),
  (0x010101021822245468808cb0c2,0xe620ee9f),
  (0x010101021824424c708294a8c0,0xdc266515),
  (0x010101021824425468828cb0c0,0xf8266515),
  (0x01010102182c4244708294a0c8,0x94a0f7ce),
  (0x01010102182c4254608284b0c8,0x95a077ce),
  (0x010101021834424468828ca0d0,0x9484f7ce),
  (0x010101021834424c608284a8d0,0xb084f7ce),
  (0x010101021c244248708290a8c4,0x951637ce),
  (0x010101021c244250688288b0c4,0x953237ce),
  (0x010101021c284244708290a4c8,0x9510f7ce),
  (0x010101021c284250648284b0c8,0x953077ce),
  (0x010101021c304244688288a4d0,0x9502f7ce),
  (0x010101021c304248648284a8d0,0x950677ce),
  (0x010101022438424854828c90e0,0x9416b7ce),
  (0x010101022438424c50828894e0,0x9432b7ce),
  (0x010101022834424458828c90e0,0x9414f7ce),
  (0x010101022834424c50828498e0,0xb014f7ce),
  (0x010101022c30424458828894e0,0x9422f7ce),
  (0x010101022c30424854828498e0,0x942677ce),
  (0x010101041010222c444a8689f0,0x11d39758),
  (0x010101041010242a424c8689f0,0xe539758),
  (0x010101041018222c444a8688f0,0x4cd9c697),
  (0x010101041018222c4648848af0,0x68d9c697),
  (0x010101041018242a424c8688f0,0x45d9c697),
  (0x010101041018242a4648828cf0,0x29d9c697),
  (0x0101010410182628424c848af0,0x6559c697),
  (0x0101010410182628444a828cf0,0x2d59c697),
  (0x010101081010222c444a8688f0,0x81de5654),
  (0x010101081010222c444a8689f0,0x81dc575c),
  (0x010101081010222c4648848af0,0x11de5654),
  (0x010101081010242a424c8688f0,0x8c5e5654),
  (0x010101081010242a424c8689f0,0x8c5c575c),
  (0x010101081010242a4648828cf0,0x11de8e54),
  (0x0101010810102628424c848af0,0xe5e5654),
  (0x0101010810102628444a828cf0,0x625e5654),
  (0x010101081011222c444a8688f0,0x81dc575d),
  (0x010101081011222c4648848af0,0x11dc575d),
  (0x010101081011242a424c8688f0,0x8c5c575d),
  (0x010101081011242a4648828cf0,0x11dc8f5d),
  (0x0101010810112628424c848af0,0xe5c575d),
  (0x0101010810112628444a828cf0,0x625c575d),
  (0x010101081018222c444a8688f0,0x81de5655),
  (0x010101081018222c4648848af0,0x11de5655),
  (0x010101081018242a424c8688f0,0x8c5e5655),
  (0x010101081018242a4648828cf0,0x11de8e55),
  (0x0101010810182628424c848af0,0xe5e5655),
  (0x0101010810182628444a828cf0,0x625e5655),
  (0x010101091010222c444a8688f0,0x81dc575e),
  (0x010101091010222c4648848af0,0x11dc575e),
  (0x010101091010242a424c8688f0,0x8c5c575e),
  (0x010101091010242a4648828cf0,0x11dc8f5e),
  (0x0101010910102628424c848af0,0xe5c575e),
  (0x0101010910102628444a828cf0,0x625c575e),
  (0x010101101010222c444a8688f0,0xaf2e622),
  (0x010101101010222c444a8689f0,0xaf2e629),
  (0x010101101010222c4648848af0,0x42f2e622),
  (0x010101101010242a424c8688f0,0x1572e622),
  (0x010101101010242a424c8689f0,0x1572e629),
  (0x010101101010242a4648828cf0,0xa172e622),
  (0x0101011010102628424c848af0,0x5472e622),
  (0x0101011010102628444a828cf0,0xaf8ce22),
  (0x010101101011222c444a8688f0,0xae2e72e),
  (0x010101101011222c4648848af0,0x42e2e72e),
  (0x010101101011242a424c8688f0,0x1562e72e),
  (0x010101101011242a4648828cf0,0xa162e72e),
  (0x0101011010112628424c848af0,0x5462e72e),
  (0x0101011010112628444a828cf0,0xae8cf2e),
  (0x010101101018222c444a8688f0,0x81fc5579),
  (0x010101101018222c4648848af0,0x11fc5579),
  (0x010101101018242a424c8688f0,0x8c7c5579),
  (0x010101101018242a4648828cf0,0x11fc8d79),
  (0x0101011010182628424c848af0,0xe7c5579),
  (0x0101011010182628444a828cf0,0x627c5579),
  (0x0101011010222c40444a8689f0,0x18d51f48),
  (0x0101011010222c444a808688f0,0xe0d89e3b),
  (0x0101011010222c444a808689f0,0xc0d89f4b),
  (0x0101011010222c444a818688f0,0xc0d89f4d),
  (0x0101011010222c464880848af0,0xe0d51e3b),
  (0x0101011010222c464881848af0,0xc0d51f4d),
  (0x0101011010242a40424c8689f0,0x18d4e748),
  (0x0101011010242a424c808688f0,0xe0d8d63b),
  (0x0101011010242a424c808689f0,0xc4589f4b),
  (0x0101011010242a424c818688f0,0xc0d8d74d),
  (0x0101011010242a464880828cf0,0xe0d4e63b),
  (0x0101011010242a464881828cf0,0xc0d4e74d),
  (0x01010110102628424c80848af0,0xe4551e3b),
  (0x01010110102628424c81848af0,0xc4551f4d),
  (0x01010110102628444a80828cf0,0xe454e63b),
  (0x01010110102628444a81828cf0,0xc454e74d),
  (0x0101011011222c444a808688f0,0xc0d89f4c),
  (0x0101011011222c464880848af0,0xc0d51f4c),
  (0x0101011011242a424c808688f0,0xc0d8d74c),
  (0x0101011011242a464880828cf0,0xc0d4e74c),
  (0x01010110112628424c80848af0,0xc4551f4c),
  (0x01010110112628444a80828cf0,0xc454e74c),
  (0x0101011018222c444a808688f0,0xe0cc9d0a),
  (0x0101011018222c464880848af0,0xe458d68f),
  (0x0101011018242a424c808688f0,0xe44c9d0a),
  (0x0101011018242a464880828cf0,0xe4589e8f),
  (0x01010110182628424c80848af0,0xe0d8d68f),
  (0x01010110182628444a80828cf0,0xe0d89e8f),
  (0x0101020202020c31546898a4c2,0x4c197e1a),
  (0x0101020202020c31586494a8c2,0x4c897e1a),
  (0x0101020202020c32546898a4c1,0x5397e1a),
  (0x0101020202020c32586494a8c1,0x5a97e1a),
  (0x0101020202020c34516898a2c4,0x41997e1a),
  (0x0101020202020c34526898a1c4,0x8b97e1a),
  (0x0101020202020c34586192a8c4,0x40b97e1a),
  (0x0101020202020c34586291a8c4,0x9997e1a),
  (0x0101020202020c38516494a2c8,0x419b3e1a),
  (0x0101020202020c38526494a1c8,0x8bb3e1a),
  (0x0101020202020c38546192a4c8,0x40bb3e1a),
  (0x0101020202020c38546291a4c8,0x99b3e1a),
  (0x0101020202030c30546898a4c0,0x5397e23),
  (0x0101020202030c30546898a4c2,0x5397e25),
  (0x0101020202030c30586494a8c0,0x53b3e23),
  (0x0101020202030c30586494a8c2,0x53b3e25),
  (0x0101020202030c34506898a0c4,0x8b97e23),
  (0x0101020202030c34586090a8c4,0x9997e23),
  (0x0101020202030c38506494a0c8,0x8bb3e23),
  (0x0101020202030c38546090a4c8,0x99b3e23),
  (0x01010202020314284c7098a4c0,0x5477e23),
  (0x01010202020314284c7098a4c2,0x5477e25),
  (0x010102020203142858648cb0c0,0x5573e23),
  (0x010102020203142858648cb0c2,0x21477e25),
  (0x010102020203142c487098a0c4,0x8c77e23),
  (0x010102020203142c586088b0c4,0x9c37e23),
  (0x010102020203143848648ca0d0,0x8d73e23),
  (0x01010202020314384c6088a4d0,0x9d33e23),
  (0x01010202020318244c7094a8c0,0x54afe23),
  (0x01010202020318244c7094a8c2,0x54afe25),
  (0x010102020203182454688cb0c0,0x558fe23),
  (0x010102020203182454688cb0c2,0x214afe25),
  (0x010102020203182c447094a0c8,0x8cafe23),
  (0x010102020203182c546084b0c8,0x9ca7e23),
  (0x010102020203183444688ca0d0,0x8d8fe23),
  (0x01010202020318344c6084a8d0,0x9d87e23),
  (0x0101020202031c24487090a8c4,0xa177e23),
  (0x0101020202031c24506888b0c4,0xa337e23),
  (0x0101020202031c28447090a4c8,0xa1afe23),
  (0x0101020202031c28506484b0c8,0xa3a7e23),
  (0x0101020202031c30446888a4d0,0xa52fe23),
  (0x0101020202031c30486484a8d0,0xa567e23),
  (0x010102020203243848548c90e0,0xa973e23),
  (0x01010202020324384c508894e0,0xab33e23),
  (0x010102020203283444588c90e0,0xa98fe23),
  (0x01010202020328344c508498e0,0xab87e23),
  (0x0101020202032c3044588894e0,0xac2fe23),
  (0x0101020202032c3048548498e0,0xac67e23),
  (0x0101020202080c31546898a4c2,0x4c8d3d43),
  (0x0101020202080c31586494a8c2,0x4c1d3d43),
  (0x0101020202080c32546898a4c1,0x5ad3d43),
  (0x0101020202080c32586494a8c1,0x53d3d43),
  (0x0101020202080c34516898a2c4,0x458d3d43),
  (0x0101020202080c34526898a1c4,0xcad3d43),
  (0x0101020202080c34586192a8c4,0x443d3d43),
  (0x0101020202080c34586291a8c4,0xd1d3d43),
  (0x0101020202080c38516494a2c8,0x419d3d43),
  (0x0101020202080c38526494a1c8,0x8bd3d43),
  (0x0101020202080c38546192a4c8,0x40bd3d43),
  (0x0101020202080c38546291a4c8,0x99d3d43),
  (0x01010202020c2130546898a4c2,0x6c6be6c),
  (0x01010202020c2130586494a8c2,0x6c4fe6c),
  (0x01010202020c3054688198a4c2,0xb016be6f),
  (0x01010202020c3054688398a4c0,0xb016be70),
  (0x01010202020c3058648194a8c2,0xb014fe6f),
  (0x01010202020c3058648394a8c0,0xb014fe70),
  (0x01010202020c3154688098a4c2,0xd084fd44),
  (0x01010202020c3158648094a8c2,0xd014fd44),
  (0x01010202020c3254688098a4c1,0xd084fd63),
  (0x01010202020c3258648094a8c1,0xd014fd63),
  (0x01010202020c3450688398a0c4,0xa216be70),
  (0x01010202020c3451688098a2c4,0xc216bd44),
  (0x01010202020c3452688098a1c4,0xc216bd63),
  (0x01010202020c3458608390a8c4,0xa0c6be70),
  (0x01010202020c3458618092a8c4,0xc0c6bd44),
  (0x01010202020c3458628091a8c4,0xc0c6bd63),
  (0x01010202020c3850648394a0c8,0xa214fe70),
  (0x01010202020c3851648094a2c8,0xc214fd44),
  (0x01010202020c3852648094a1c8,0xc214fd63),
  (0x01010202020c3854608390a4c8,0xa0c4fe70),
  (0x01010202020c3854618092a4c8,0xc0c4fd44),
  (0x01010202020c3854628091a4c8,0xc0c4fd63),
  (0x01010202021421284c7098a4c2,0x22a8fe6c),
  (0x010102020214212858648cb0c2,0x6a8fe6c),
  (0x010102020214284c708198a4c2,0xb032be6f),
  (0x010102020214284c708398a4c0,0xb032be70),
  (0x010102020214285864818cb0c2,0xb022fe6f),
  (0x010102020214285864838cb0c0,0xb022fe70),
  (0x0101020202142c48708398a0c4,0xa232be70),
  (0x0101020202142c58608388b0c4,0xa0b8be70),
  (0x010102020214384864838ca0d0,0xa222fe70),
  (0x010102020214384c608388a4d0,0xa0a8fe70),
  (0x01010202021821244c7094a8c2,0x22a73e6c),
  (0x010102020218212454688cb0c2,0x6a73e6c),
  (0x010102020218244c708194a8c2,0xb0347e6f),
  (0x010102020218244c708394a8c0,0xb0347e70),
  (0x010102020218245468818cb0c2,0xb0267e6f),
  (0x010102020218245468838cb0c0,0xb0267e70),
  (0x0101020202182c44708394a0c8,0xa2347e70),
  (0x0101020202182c54608384b0c8,0xa0b53e70),
  (0x010102020218344468838ca0d0,0xa2267e70),
  (0x010102020218344c608384a8d0,0xa0a73e70),
  (0x01010202021c2448708390a8c4,0xa1c2be70),
  (0x01010202021c2450688388b0c4,0xa198be70),
  (0x01010202021c2844708390a4c8,0xa1c47e70),
  (0x01010202021c2850648384b0c8,0xa1953e70),
  (0x01010202021c3044688388a4d0,0xa1a87e70),
  (0x01010202021c3048648384a8d0,0xa1a33e70),
  (0x010102020224384854838c90e0,0xa142fe70),
  (0x010102020224384c50838894e0,0xa118fe70),
  (0x010102020228344458838c90e0,0xa1467e70),
  (0x010102020228344c50838498e0,0xa1173e70),
  (0x01010202022c304458838894e0,0xa1387e70),
  (0x01010202022c304854838498e0,0xa1333e70),
  (0x01010202030c2030546898a4c2,0x746bd74),
  (0x01010202030c2030586494a8c2,0x744fd74),
  (0x01010202030c3054688098a4c0,0xf016ae69),
  (0x01010202030c3054688098a4c2,0xd016bd77),
  (0x01010202030c3054688298a4c0,0xd016bd7a),
  (0x01010202030c3058648094a8c0,0xf014ee69),
  (0x01010202030c3058648094a8c2,0xd014fd77),
  (0x01010202030c3058648294a8c0,0xd014fd7a),
  (0x01010202030c3450688098a0c4,0xe216ae69),
  (0x01010202030c3450688298a0c4,0xc216bd7a),
  (0x01010202030c3458608090a8c4,0xe0c6ae69),
  (0x01010202030c3458608290a8c4,0xc0c6bd7a),
  (0x01010202030c3850648094a0c8,0xe214ee69),
  (0x01010202030c3850648294a0c8,0xc214fd7a),
  (0x01010202030c3854608090a4c8,0xe0c4ee69),
  (0x01010202030c3854608290a4c8,0xc0c4fd7a),
  (0x01010202031420284c7098a4c2,0x2328fd74),
  (0x010102020314202858648cb0c2,0x728fd74),
  (0x010102020314284c708098a4c0,0xf032ae69),
  (0x010102020314284c708098a4c2,0xd032bd77),
  (0x010102020314284c708298a4c0,0xd032bd7a),
  (0x010102020314285864808cb0c0,0xf022ee69),
  (0x010102020314285864808cb0c2,0xd022fd77),
  (0x010102020314285864828cb0c0,0xd022fd7a),
  (0x0101020203142c48708098a0c4,0xe232ae69),
  (0x0101020203142c48708298a0c4,0xc232bd7a),
  (0x0101020203142c58608088b0c4,0xe0b8ae69),
  (0x0101020203142c58608288b0c4,0xc0b8bd7a),
  (0x010102020314384864808ca0d0,0xe222ee69),
  (0x010102020314384864828ca0d0,0xc222fd7a),
  (0x010102020314384c608088a4d0,0xe0a8ee69),
  (0x010102020314384c608288a4d0,0xc0a8fd7a),
  (0x01010202031820244c7094a8c2,0x23273d74),
  (0x010102020318202454688cb0c2,0x7273d74),
  (0x010102020318244c708094a8c0,0xf0346e69),
  (0x010102020318244c708094a8c2,0xd0347d77),
  (0x010102020318244c708294a8c0,0xd0347d7a),
  (0x010102020318245468808cb0c0,0xf0266e69),
  (0x010102020318245468808cb0c2,0xd0267d77),
  (0x010102020318245468828cb0c0,0xd0267d7a),
  (0x0101020203182c44708094a0c8,0xe2346e69),
  (0x0101020203182c44708294a0c8,0xc2347d7a),
  (0x0101020203182c54608084b0c8,0xe0b52e69),
  (0x0101020203182c54608284b0c8,0xc0b53d7a),
  (0x010102020318344468808ca0d0,0xe2266e69),
  (0x010102020318344468828ca0d0,0xc2267d7a),
  (0x010102020318344c608084a8d0,0xe0a72e69),
  (0x010102020318344c608284a8d0,0xc0a73d7a),
  (0x01010202031c2448708090a8c4,0xe1c2ae69),
  (0x01010202031c2448708290a8c4,0xc1c2bd7a),
  (0x01010202031c2450688088b0c4,0xe198ae69),
  (0x01010202031c2450688288b0c4,0xc198bd7a),
  (0x01010202031c2844708090a4c8,0xe1c46e69),
  (0x01010202031c2844708290a4c8,0xc1c47d7a),
  (0x01010202031c2850648084b0c8,0xe1952e69),
  (0x01010202031c2850648284b0c8,0xc1953d7a),
  (0x01010202031c3044688088a4d0,0xe1a86e69),
  (0x01010202031c3044688288a4d0,0xc1a87d7a),
  (0x01010202031c3048648084a8d0,0xe1a32e69),
  (0x01010202031c3048648284a8d0,0xc1a33d7a),
  (0x010102020324384854808c90e0,0xe142ee69),
  (0x010102020324384854828c90e0,0xc142fd7a),
  (0x010102020324384c50808894e0,0xe118ee69),
  (0x010102020324384c50828894e0,0xc118fd7a),
  (0x010102020328344458808c90e0,0xe1466e69),
  (0x010102020328344458828c90e0,0xc1467d7a),
  (0x010102020328344c50808498e0,0xe1172e69),
  (0x010102020328344c50828498e0,0xc1173d7a),
  (0x01010202032c304458808894e0,0xe1386e69),
  (0x01010202032c304458828894e0,0xc1387d7a),
  (0x01010202032c304854808498e0,0xe1332e69),
  (0x01010202032c304854828498e0,0xc1333d7a),
  (0x0101020204041829516081b2cc,0x80a77751),
  (0x0101020204041829516081b4ca,0x84357751),
  (0x0101020204041831496081aad4,0x80b57751),
  (0x0101020204041831496081acd2,0x84277751),
  (0x0101020204041928506181b2cc,0x81177751),
  (0x0101020204041928506181b4ca,0x85857751),
  (0x0101020204041930486181aad4,0x81337751),
  (0x0101020204041930486181acd2,0x85a17751),
  (0x01010202040428314950819ae4,0x81957751),
  (0x01010202040428314950819ce2,0x85077751),
  (0x01010202040429304851819ae4,0x81a37751),
  (0x01010202040429304851819ce2,0x85317751),
  (0x0101020204080c31546898a4c2,0x53de504),
  (0x0101020204080c31586494a8c2,0x5ade504),
  (0x0101020204080c32546898a4c1,0x4c1de504),
  (0x0101020204080c32586494a8c1,0x4c8de504),
  (0x0101020204080c34516898a2c4,0x8bde504),
  (0x0101020204080c34526898a1c4,0x419de504),
  (0x0101020204080c34586192a8c4,0x99de504),
  (0x0101020204080c34586291a8c4,0x40bde504),
  (0x0101020204080c38516494a2c8,0x8bfa504),
  (0x0101020204080c38526494a1c8,0x419fa504),
  (0x0101020204080c38546192a4c8,0x99fa504),
  (0x0101020204080c38546291a4c8,0x40bfa504),
  (0x0101020208080c31546898a4c2,0x5af2e34),
  (0x0101020208080c31586494a8c2,0x53f2e34),
  (0x0101020208080c32546898a4c1,0x4c8f2e34),
  (0x0101020208080c32586494a8c1,0x4c1f2e34),
  (0x0101020208080c34516898a2c4,0xcaf2e34),
  (0x0101020208080c34526898a1c4,0x458f2e34),
  (0x0101020208080c34586192a8c4,0xd1f2e34),
  (0x0101020208080c34586291a8c4,0x443f2e34),
  (0x0101020208080c38516494a2c8,0x8bf2e34),
  (0x0101020208080c38526494a1c8,0x419f2e34),
  (0x0101020208080c38546192a4c8,0x99f2e34),
  (0x0101020208080c38546291a4c8,0x40bf2e34),
  (0x01010202080c3154688098a4c2,0xe81cec8a),
  (0x01010202080c3158648094a8c2,0xe88cec8a),
  (0x01010202080c3254688098a4c1,0xe81ce58a),
  (0x01010202080c3258648094a8c1,0xe88ce58a),
  (0x01010202080c3451688098a2c4,0xe11cec8a),
  (0x01010202080c3452688098a1c4,0xe11ce58a),
  (0x01010202080c3458618092a8c4,0xe0acec8a),
  (0x01010202080c3458628091a8c4,0xe0ace58a),
  (0x01010202080c3851648094a2c8,0xe50cec8a),
  (0x01010202080c3852648094a1c8,0xe50ce58a),
  (0x01010202080c3854618092a4c8,0xe42cec8a),
  (0x01010202080c3854628091a4c8,0xe42ce58a),
  (0x010102020c102130546898a4c2,0x774e50c),
  (0x010102020c102130586494a8c2,0x2374e50c),
  (0x010102020c202130546898a4c2,0x7c6ae3d),
  (0x010102020c202130586494a8c2,0x7c4ee3d),
  (0x010102020c203054688198a4c2,0xa7b0a6a1),
  (0x010102020c203058648194a8c2,0xa7b426a1),
  (0x010102020c213054688098a4c2,0xe6b0a6a2),
  (0x010102020c213058648094a8c2,0xe6b426a2),
  (0x010102020c304054688198a4c2,0xbc14e614),
  (0x010102020c304054688398a4c0,0xdc14e511),
  (0x010102020c304058648194a8c2,0xbc16a614),
  (0x010102020c304058648394a8c0,0xdc16a511),
  (0x010102020c304154688298a4c0,0xdc14e516),
  (0x010102020c304158648294a8c0,0xdc16a516),
  (0x010102020c304254688198a4c0,0xf816a516),
  (0x010102020c304258648194a8c0,0xf814e516),
  (0x010102020c305468808198a4c2,0xf016ae62),
  (0x010102020c305468808398a4c0,0xf016ae6a),
  (0x010102020c305468818298a4c0,0xd022efcd),
  (0x010102020c305864808194a8c2,0xf014ee62),
  (0x010102020c305864808394a8c0,0xf014ee6a),
  (0x010102020c305864818294a8c0,0xd0266fcd),
  (0x010102020c314054688098a4c2,0xdc14ec0b),
  (0x010102020c314058648094a8c2,0xdc84ec0b),
  (0x010102020c315468808098a4c2,0xf084f536),
  (0x010102020c315864808094a8c2,0xf014f536),
  (0x010102020c324054688098a4c1,0xdc14e50b),
  (0x010102020c324058648094a8c1,0xdc84e50b),
  (0x010102020c325468808098a4c1,0xf084ee36),
  (0x010102020c325864808094a8c1,0xf014ee36),
  (0x010102020c344050688398a0c4,0x9d306ea3),
  (0x010102020c344051688098a2c4,0xdca0e59c),
  (0x010102020c344052688098a1c4,0xf910e59c),
  (0x010102020c344058608390a8c4,0x9da06ea3),
  (0x010102020c344058618092a8c4,0xdd10e59c),
  (0x010102020c344058628091a8c4,0xf8a0e59c),
  (0x010102020c344150688298a0c4,0x98b42fcf),
  (0x010102020c344158608290a8c4,0x99942fcf),
  (0x010102020c344250688198a0c4,0xd1942fcf),
  (0x010102020c344258608190a8c4,0xd0b42fcf),
  (0x010102020c345068808398a0c4,0xe216ae6a),
  (0x010102020c345068818298a0c4,0xc222efcd),
  (0x010102020c345168808098a2c4,0xe216b536),
  (0x010102020c345268808098a1c4,0xe216ae36),
  (0x010102020c345860808390a8c4,0xe0c6ae6a),
  (0x010102020c345860818290a8c4,0xc142efcd),
  (0x010102020c345861808092a8c4,0xe0c6b536),
  (0x010102020c345862808091a8c4,0xe0c6ae36),
  (0x010102020c384050648394a0c8,0x9d322ea3),
  (0x010102020c384051648094a2c8,0xdca6259c),
  (0x010102020c384052648094a1c8,0xf916259c),
  (0x010102020c384054608390a4c8,0x9da22ea3),
  (0x010102020c384054618092a4c8,0xdd16259c),
  (0x010102020c384054628091a4c8,0xf8a6259c),
  (0x010102020c384150648294a0c8,0x98b0afcf),
  (0x010102020c384154608290a4c8,0x9990afcf),
  (0x010102020c384250648194a0c8,0xd190afcf),
  (0x010102020c384254608190a4c8,0xd0b0afcf),
  (0x010102020c385064808394a0c8,0xe214ee6a),
  (0x010102020c385064818294a0c8,0xc2266fcd),
  (0x010102020c385164808094a2c8,0xe214f536),
  (0x010102020c385264808094a1c8,0xe214ee36),
  (0x010102020c385460808390a4c8,0xe0c4ee6a),
  (0x010102020c385460818290a4c8,0xc1466fcd),
  (0x010102020c385461808092a4c8,0xe0c4f536),
  (0x010102020c385462808091a4c8,0xe0c4ee36),
  (0x01010202101421284c7098a4c2,0x6f4e690),
  (0x010102021014212858648cb0c2,0x22f4e690),
  (0x01010202101821244c7094a8c2,0x6f6a690),
  (0x010102021018212454688cb0c2,0x22f6a690),
  (0x010102021418202c4449848af0,0x73957e7),
  (0x010102021418202c44498688f0,0x73957e9),
  (0x010102021418202c444a8489f0,0x233957e7),
  (0x010102021418202c444a8588f0,0x233b17e9),
  (0x010102021418202c4548848af0,0x73b17e9),
  (0x010102021418202c46488489f0,0x233957e9),
  (0x0101020214182428404c858af0,0xc81767d1),
  (0x0101020214182428404c8689f0,0xc81ae7d1),
  (0x0101020214182428414c848af0,0x21e97aea),
  (0x01010202141824284448838cf0,0x5fb94ee),
  (0x0101020214182428444a818cf0,0x5e97aea),
  (0x0101020214183044486180acd2,0x3057bae8),
  (0x01010202142021284c7098a4c2,0x23a8ee3d),
  (0x010102021420212858648cb0c2,0x7a8ee3d),
  (0x010102021420284c708198a4c2,0xa786a6a1),
  (0x010102021420285864818cb0c2,0xa7a626a1),
  (0x010102021421284c708098a4c2,0xe686a6a2),
  (0x010102021421285864808cb0c2,0xe6a626a2),
  (0x010102021428404c708198a4c2,0xbc22e614),
  (0x010102021428404c708398a4c0,0xdc22e511),
  (0x010102021428405864818cb0c2,0xbc32a614),
  (0x010102021428405864838cb0c0,0xdc32a511),
  (0x010102021428414c708298a4c0,0xdc22e516),
  (0x010102021428415864828cb0c0,0xdc32a516),
  (0x010102021428424c708198a4c0,0xf832a516),
  (0x010102021428425864818cb0c0,0xf822e516),
  (0x0101020214284c70808198a4c2,0xf032ae62),
  (0x0101020214284c70808398a4c0,0xf032ae6a),
  (0x0101020214284c70818298a4c0,0xd014efcd),
  (0x010102021428586480818cb0c2,0xf022ee62),
  (0x010102021428586480838cb0c0,0xf022ee6a),
  (0x010102021428586481828cb0c0,0xd0346fcd),
  (0x01010202142c4048708398a0c4,0x9d066ea3),
  (0x01010202142c4058608388b0c4,0x9d846ea3),
  (0x01010202142c4148708298a0c4,0x98a62fcf),
  (0x01010202142c4158608288b0c4,0x99a22fcf),
  (0x01010202142c4248708198a0c4,0xd1a22fcf),
  (0x01010202142c4258608188b0c4,0xd0a62fcf),
  (0x01010202142c4870808398a0c4,0xe232ae6a),
  (0x01010202142c4870818298a0c4,0xc214efcd),
  (0x01010202142c5860808388b0c4,0xe0b8ae6a),
  (0x01010202142c5860818288b0c4,0xc118efcd),
  (0x010102021438404864838ca0d0,0x9d162ea3),
  (0x010102021438404c608388a4d0,0x9d942ea3),
  (0x010102021438414864828ca0d0,0x9886afcf),
  (0x010102021438414c608288a4d0,0x9982afcf),
  (0x010102021438424864818ca0d0,0xd182afcf),
  (0x010102021438424c608188a4d0,0xd086afcf),
  (0x010102021438486480838ca0d0,0xe222ee6a),
  (0x010102021438486481828ca0d0,0xc2346fcd),
  (0x0101020214384c60808388a4d0,0xe0a8ee6a),
  (0x0101020214384c60818288a4d0,0xc1386fcd),
  (0x01010202182021244c7094a8c2,0x23a72e3d),
  (0x010102021820212454688cb0c2,0x7a72e3d),
  (0x010102021820244c708194a8c2,0xa784e6a1),
  (0x010102021820245468818cb0c2,0xa7a0e6a1),
  (0x010102021821244c708094a8c2,0xe684e6a2),
  (0x010102021821245468808cb0c2,0xe6a0e6a2),
  (0x010102021824404c708194a8c2,0xbc266614),
  (0x010102021824404c708394a8c0,0xdc266511),
  (0x010102021824405468818cb0c2,0xbc346614),
  (0x010102021824405468838cb0c0,0xdc346511),
  (0x010102021824414c708294a8c0,0xdc266516),
  (0x010102021824415468828cb0c0,0xdc346516),
  (0x010102021824424c708194a8c0,0xf8346516),
  (0x010102021824425468818cb0c0,0xf8266516),
  (0x0101020218244c70808194a8c2,0xf0346e62),
  (0x0101020218244c70808394a8c0,0xf0346e6a),
  (0x0101020218244c70818294a8c0,0xd016afcd),
  (0x010102021824546880818cb0c2,0xf0266e62),
  (0x010102021824546880838cb0c0,0xf0266e6a),
  (0x010102021824546881828cb0c0,0xd032afcd),
  (0x01010202182c4044708394a0c8,0x9d02eea3),
  (0x01010202182c4054608384b0c8,0x9d82aea3),
  (0x01010202182c4144708294a0c8,0x98a0efcf),
  (0x01010202182c4154608284b0c8,0x99a06fcf),
  (0x01010202182c4244708194a0c8,0xd1a06fcf),
  (0x01010202182c4254608184b0c8,0xd0a0efcf),
  (0x01010202182c4470808394a0c8,0xe2346e6a),
  (0x01010202182c4470818294a0c8,0xc216afcd),
  (0x01010202182c5460808384b0c8,0xe0b52e6a),
  (0x01010202182c5460818284b0c8,0xc1172fcd),
  (0x010102021834404468838ca0d0,0x9d10eea3),
  (0x010102021834404c608384a8d0,0x9d90aea3),
  (0x010102021834414468828ca0d0,0x9884efcf),
  (0x010102021834414c608284a8d0,0x99846fcf),
  (0x010102021834424468818ca0d0,0xd1846fcf),
  (0x010102021834424c608184a8d0,0xd084efcf),
  (0x010102021834446880838ca0d0,0xe2266e6a),
  (0x010102021834446881828ca0d0,0xc232afcd),
  (0x0101020218344c60808384a8d0,0xe0a72e6a),
  (0x0101020218344c60818284a8d0,0xc1332fcd),
  (0x010102021c244048708390a8c4,0x9c266ea3),
  (0x010102021c244050688388b0c4,0x9c346ea3),
  (0x010102021c244148708290a8c4,0x99162fcf),
  (0x010102021c244150688288b0c4,0x99322fcf),
  (0x010102021c244248708190a8c4,0xd1322fcf),
  (0x010102021c244250688188b0c4,0xd1162fcf),
  (0x010102021c244870808390a8c4,0xe1c2ae6a),
  (0x010102021c244870818290a8c4,0xc0c4efcd),
  (0x010102021c245068808388b0c4,0xe198ae6a),
  (0x010102021c245068818288b0c4,0xc0a8efcd),
  (0x010102021c284044708390a4c8,0x9c22eea3),
  (0x010102021c284050648384b0c8,0x9c32aea3),
  (0x010102021c284144708290a4c8,0x9910efcf),
  (0x010102021c284150648284b0c8,0x99306fcf),
  (0x010102021c284244708190a4c8,0xd1306fcf),
  (0x010102021c284250648184b0c8,0xd110efcf),
  (0x010102021c284470808390a4c8,0xe1c46e6a),
  (0x010102021c284470818290a4c8,0xc0c6afcd),
  (0x010102021c285064808384b0c8,0xe1952e6a),
  (0x010102021c285064818284b0c8,0xc0a72fcd),
  (0x010102021c304044688388a4d0,0x9c14eea3),
  (0x010102021c304048648384a8d0,0x9c16aea3),
  (0x010102021c304144688288a4d0,0x9902efcf),
  (0x010102021c304148648284a8d0,0x99066fcf),
  (0x010102021c304244688188a4d0,0xd1066fcf),
  (0x010102021c304248648184a8d0,0xd102efcf),
  (0x010102021c304468808388a4d0,0xe1a86e6a),
  (0x010102021c304468818288a4d0,0xc0b8afcd),
  (0x010102021c304864808384a8d0,0xe1a32e6a),
  (0x010102021c304864818284a8d0,0xc0b52fcd),
  (0x01010202242830444850819ce2,0xce02afd0),
  (0x010102022438404854838c90e0,0x9ca62ea3),
  (0x010102022438404c50838894e0,0x9cb42ea3),
  (0x010102022438414854828c90e0,0x9816afcf),
  (0x010102022438414c50828894e0,0x9832afcf),
  (0x010102022438424854818c90e0,0xd032afcf),
  (0x010102022438424c50818894e0,0xd016afcf),
  (0x010102022438485480838c90e0,0xe142ee6a),
  (0x010102022438485481828c90e0,0xc1c46fcd),
  (0x0101020224384c5080838894e0,0xe118ee6a),
  (0x0101020224384c5081828894e0,0xc1a86fcd),
  (0x010102022834404458838c90e0,0x9ca0eea3),
  (0x010102022834404c50838498e0,0x9cb0aea3),
  (0x010102022834414458828c90e0,0x9814efcf),
  (0x010102022834414c50828498e0,0x98346fcf),
  (0x010102022834424458818c90e0,0xd0346fcf),
  (0x010102022834424c50818498e0,0xd014efcf),
  (0x010102022834445880838c90e0,0xe1466e6a),
  (0x010102022834445881828c90e0,0xc1c2afcd),
  (0x0101020228344c5080838498e0,0xe1172e6a),
  (0x0101020228344c5081828498e0,0xc1a32fcd),
  (0x010102022c30404458838894e0,0x9c84eea3),
  (0x010102022c30404854838498e0,0x9c86aea3),
  (0x010102022c30414458828894e0,0x9822efcf),
  (0x010102022c30414854828498e0,0x98266fcf),
  (0x010102022c30424458818894e0,0xd0266fcf),
  (0x010102022c30424854818498e0,0xd022efcf),
  (0x010102022c30445880838894e0,0xe1386e6a),
  (0x010102022c30445881828894e0,0xc198afcd),
  (0x010102022c30485480838498e0,0xe1332e6a),
  (0x010102022c30485481828498e0,0xc1952fcd),
  (0x010102030c102030546898a4c2,0x774e506),
  (0x010102030c102030586494a8c2,0x2374e506),
  (0x010102030c202030546898a4c2,0x7c6ae38),
  (0x010102030c202030586494a8c2,0x7c4ee38),
  (0x010102030c203054688098a4c2,0xe730a59e),
  (0x010102030c203058648094a8c2,0xe734259e),
  (0x010102030c304054688098a4c2,0xdc14e512),
  (0x010102030c304054688298a4c0,0xdc14e513),
  (0x010102030c304058648094a8c2,0xdc16a512),
  (0x010102030c304058648294a8c0,0xdc16a513),
  (0x010102030c305468808098a4c2,0xf016ae60),
  (0x010102030c305468808298a4c0,0xf016ae6b),
  (0x010102030c305864808094a8c2,0xf014ee60),
  (0x010102030c305864808294a8c0,0xf014ee6b),
  (0x010102030c344050688298a0c4,0x9d306ea4),
  (0x010102030c344058608290a8c4,0x9da06ea4),
  (0x010102030c345068808298a0c4,0xe216ae6b),
  (0x010102030c345860808290a8c4,0xe0c6ae6b),
  (0x010102030c384050648294a0c8,0x9d322ea4),
  (0x010102030c384054608290a4c8,0x9da22ea4),
  (0x010102030c385064808294a0c8,0xe214ee6b),
  (0x010102030c385460808290a4c8,0xe0c4ee6b),
  (0x01010203101420284c7098a4c2,0x774e58c),
  (0x010102031014202858648cb0c2,0x2374e58c),
  (0x01010203101820244c7094a8c2,0x776a58c),
  (0x010102031018202454688cb0c2,0x2376a58c),
  (0x0101020314182428404c848af0,0x14a73ec8),
  (0x01010203141824284448828cf0,0x5573eca),
  (0x01010203142020284c7098a4c2,0x23a8ee38),
  (0x010102031420202858648cb0c2,0x7a8ee38),
  (0x010102031420284c708098a4c2,0xe706a59e),
  (0x010102031420285864808cb0c2,0xe726259e),
  (0x010102031428404c708098a4c2,0xdc22e512),
  (0x010102031428404c708298a4c0,0xdc22e513),
  (0x010102031428405864808cb0c2,0xf822e512),
  (0x010102031428405864828cb0c0,0xdc32a513),
  (0x0101020314284c70808098a4c2,0xf032ae60),
  (0x0101020314284c70808298a4c0,0xf032ae6b),
  (0x010102031428586480808cb0c2,0xf022ee60),
  (0x010102031428586480828cb0c0,0xf022ee6b),
  (0x01010203142c4048708298a0c4,0x9d066ea4),
  (0x01010203142c4058608288b0c4,0x9d846ea4),
  (0x01010203142c4870808298a0c4,0xe232ae6b),
  (0x01010203142c5860808288b0c4,0xe0b8ae6b),
  (0x010102031438404864828ca0d0,0x9d162ea4),
  (0x010102031438404c608288a4d0,0x9d942ea4),
  (0x010102031438486480828ca0d0,0xe222ee6b),
  (0x0101020314384c60808288a4d0,0xe0a8ee6b),
  (0x01010203182020244c7094a8c2,0x23a72e38),
  (0x010102031820202454688cb0c2,0x7a72e38),
  (0x010102031820244c708094a8c2,0xe704e59e),
  (0x010102031820245468808cb0c2,0xe720e59e),
  (0x010102031824404c708094a8c2,0xdc266512),
  (0x010102031824404c708294a8c0,0xdc266513),
  (0x010102031824405468808cb0c2,0xf8266512),
  (0x010102031824405468828cb0c0,0xdc346513),
  (0x0101020318244c70808094a8c2,0xf0346e60),
  (0x0101020318244c70808294a8c0,0xf0346e6b),
  (0x010102031824546880808cb0c2,0xf0266e60),
  (0x010102031824546880828cb0c0,0xf0266e6b),
  (0x01010203182c4044708294a0c8,0x9d02eea4),
  (0x01010203182c4054608284b0c8,0x9d82aea4),
  (0x01010203182c4470808294a0c8,0xe2346e6b),
  (0x01010203182c5460808284b0c8,0xe0b52e6b),
  (0x010102031834404468828ca0d0,0x9d10eea4),
  (0x010102031834404c608284a8d0,0x9d90aea4),
  (0x010102031834446880828ca0d0,0xe2266e6b),
  (0x0101020318344c60808284a8d0,0xe0a72e6b),
  (0x010102031c244048708290a8c4,0x9c266ea4),
  (0x010102031c244050688288b0c4,0x9c346ea4),
  (0x010102031c244870808290a8c4,0xe1c2ae6b),
  (0x010102031c245068808288b0c4,0xe198ae6b),
  (0x010102031c284044708290a4c8,0x9c22eea4),
  (0x010102031c284050648284b0c8,0x9c32aea4),
  (0x010102031c284470808290a4c8,0xe1c46e6b),
  (0x010102031c285064808284b0c8,0xe1952e6b),
  (0x010102031c304044688288a4d0,0x9c14eea4),
  (0x010102031c304048648284a8d0,0x9c16aea4),
  (0x010102031c304468808288a4d0,0xe1a86e6b),
  (0x010102031c304864808284a8d0,0xe1a32e6b),
  (0x01010203242830444850809ce2,0xe157ec9),
  (0x010102032438404854828c90e0,0x9ca62ea4),
  (0x010102032438404c50828894e0,0x9cb42ea4),
  (0x010102032438485480828c90e0,0xe142ee6b),
  (0x0101020324384c5080828894e0,0xe118ee6b),
  (0x010102032834404458828c90e0,0x9ca0eea4),
  (0x010102032834404c50828498e0,0x9cb0aea4),
  (0x010102032834445880828c90e0,0xe1466e6b),
  (0x0101020328344c5080828498e0,0xe1172e6b),
  (0x010102032c30404458828894e0,0x9c84eea4),
  (0x010102032c30404854828498e0,0x9c86aea4),
  (0x010102032c30445880828894e0,0xe1386e6b),
  (0x010102032c30485480828498e0,0xe1332e6b),
  (0x010102041010222c444a8689f0,0x29d1bc85),
  (0x010102041010242a424c8689f0,0x2d51bc85),
  (0x010104041010222c444a8689f0,0x11d3d64e),
  (0x010104041010242a424c8689f0,0xe53d64e),
  (0x010104081010222c444a8689f0,0x2d4f8595),
  (0x010104081010242a424c8689f0,0x29cf8595),
  (0x010104081011222c444a8688f0,0x4ccdc596),
  (0x010104081011222c4648848af0,0x68cdc596),
  (0x010104081011242a424c8688f0,0x45cdc596),
  (0x010104081011242a4648828cf0,0x29cdc596),
  (0x0101040810112628424c848af0,0x654dc596),
  (0x0101040810112628444a828cf0,0x29cf8596),
  (0x010104091010222c444a8688f0,0x4ccbc698),
  (0x010104091010222c4648848af0,0x68cbc698),
  (0x010104091010242a424c8688f0,0x45cbc698),
  (0x010104091010242a4648828cf0,0x29cbc698),
  (0x0101040910102628424c848af0,0x654bc698),
  (0x0101040910102628444a828cf0,0x2d4bc698),
  (0x010104101010222c444a8689f0,0x11f39542),
  (0x010104101010242a424c8689f0,0xe739542),
  (0x0101041010222c40444a8689f0,0x1953dc02),
  (0x0101041010222c444a808689f0,0xe4459d8b),
  (0x0101041010242a40424c8689f0,0x1d539c83),
  (0x0101041010242a424c808689f0,0xe0c59d8b),
  (0x010108081010222c444a8689f0,0x81de5652),
  (0x010108081010242a424c8689f0,0x8c5e5652),
  (0x010108081011222c444a8688f0,0x81de5653),
  (0x010108081011222c4648848af0,0x11de5653),
  (0x010108081011242a424c8688f0,0x8c5e5653),
  (0x010108081011242a4648828cf0,0x11de8e53),
  (0x0101080810112628424c848af0,0xe5e5653),
  (0x0101080810112628444a828cf0,0x625e5653),
  (0x010108081214222440468285f8,0x18bf2ae3),
  (0x010108081214222442448087f8,0x5ef2ae4),
  (0x010108081214222442448186f8,0x5ef2ae5),
  (0x010108091010222c444a8688f0,0x81de5656),
  (0x010108091010222c4648848af0,0x11de5656),
  (0x010108091010242a424c8688f0,0x8c5e5656),
  (0x010108091010242a4648828cf0,0x11de8e56),
  (0x0101080910102628424c848af0,0xe5e5656),
  (0x0101080910102628444a828cf0,0x625e5656),
  (0x010108091214222442448086f8,0xe5c172e6),
  (0x0101080a1012222440468285f8,0x10def2d5),
  (0x0101080c1014222440468285f8,0x10df9ad8),
  (0x0101080c1014222442448087f8,0x65f9ad6),
  (0x0101080c1014222442448186f8,0x65f9ada),
  (0x0101080c1114222442448086f8,0xa58fa2e0),
  (0x0101080c1114222442448284f8,0x2e8fa2e2),
  (0x0101080c1214212442448086f8,0xa43fa2e0),
  (0x0101080c1214212442448284f8,0x2c5fa2e2),
  (0x0101080c1214222440458086f8,0xa0bfa2df),
  (0x0101080c1214222440468085f8,0x14bfa2df),
  (0x0101080c1214222441448086f8,0xa0bfa2e0),
  (0x0101080c1214222441448284f8,0x21dfa2e2),
  (0x0101080c1214222442448184f8,0x5dfa2e2),
  (0x010108101010222c444a8689f0,0x81fc5565),
  (0x010108101010242a424c8689f0,0x8c7c5565),
  (0x010108101011222c444a8688f0,0x81fc5576),
  (0x010108101011222c4648848af0,0x11fc5576),
  (0x010108101011242a424c8688f0,0x8c7c5576),
  (0x010108101011242a4648828cf0,0x11fc8d76),
  (0x0101081010112628424c848af0,0xe7c5576),
  (0x0101081010112628444a828cf0,0x627c5576),
  (0x0101081010222c40444a8689f0,0x384ed588),
  (0x0101081010222c444a808689f0,0xc0ce9d0e),
  (0x0101081010222c444a818688f0,0xc0ce9d0f),
  (0x0101081010222c464881848af0,0xa44ed692),
  (0x0101081010242a40424c8689f0,0x384e9d88),
  (0x0101081010242a424c808689f0,0xc44e9d0e),
  (0x0101081010242a424c818688f0,0xc44e9d0f),
  (0x0101081010242a464881828cf0,0xa44e9e92),
  (0x01010810102628424c81848af0,0xa0ced692),
  (0x01010810102628444a81828cf0,0xa0ce9e92),
  (0x0101081011222c444a808688f0,0xc0ce9d07),
  (0x0101081011222c464880848af0,0xe44cd58d),
  (0x0101081011242a424c808688f0,0xc44e9d07),
  (0x0101081011242a464880828cf0,0xe44c9d8d),
  (0x01010810112628424c80848af0,0xe0ccd58d),
  (0x01010810112628444a80828cf0,0xe0cc9d8d),
  (0x010109101010222c444a8688f0,0x81fa566e),
  (0x010109101010222c4648848af0,0x11fa566e),
  (0x010109101010242a424c8688f0,0x8c7a566e),
  (0x010109101010242a4648828cf0,0x11fa8e6e),
  (0x0101091010102628424c848af0,0xe7a566e),
  (0x0101091010102628444a828cf0,0x627a566e),
  (0x0101091010222c444a808688f0,0xe0cc9d0d),
  (0x0101091010222c464880848af0,0xe44ad691),
  (0x0101091010242a424c808688f0,0xe44c9d0d),
  (0x0101091010242a464880828cf0,0xe44a9e91),
  (0x01010910102628424c80848af0,0xe0cad691),
  (0x01010910102628444a80828cf0,0xe0ca9e91),
  (0x010110101010222c444a8689f0,0xaf2e619),
  (0x010110101010242a424c8689f0,0x1572e619),
  (0x010110101011222c444a8688f0,0xaf2e626),
  (0x010110101011222c4648848af0,0x42f2e626),
  (0x010110101011242a424c8688f0,0x1572e626),
  (0x010110101011242a4648828cf0,0xa172e626),
  (0x0101101010112628424c848af0,0x5472e626),
  (0x0101101010112628444a828cf0,0xaf8ce26),
  (0x0101101010222c40444a8689f0,0x19731d41),
  (0x0101101010222c444a808689f0,0xc1785d64),
  (0x0101101010222c444a818688f0,0xa1785e6d),
  (0x0101101010222c464881848af0,0xa1731e6d),
  (0x0101101010242a40424c8689f0,0x1972e541),
  (0x0101101010242a424c808689f0,0xc8785d64),
  (0x0101101010242a424c818688f0,0xa178ce6d),
  (0x0101101010242a464881828cf0,0xa172e66d),
  (0x01011010102628424c81848af0,0xa8731e6d),
  (0x01011010102628444a81828cf0,0xa872e66d),
  (0x0101101011222c444a808688f0,0xc1785d75),
  (0x0101101011222c464880848af0,0xc1731d75),
  (0x0101101011242a424c808688f0,0xc178cd75),
  (0x0101101011242a464880828cf0,0xc172e575),
  (0x01011010112628424c80848af0,0xc8731d75),
  (0x01011010112628444a80828cf0,0xc872e575),
  (0x0101101020222c40444a8689f0,0x3bd09c87),
  (0x0101101020242a40424c8689f0,0x3bd0d487),
  (0x01011010222c4040444a8689f0,0x1d631d33),
  (0x01011010222c40444a808689f0,0xf8c4c59b),
  (0x01011010222c40444a818688f0,0xbcc4c6a0),
  (0x01011010222c40464881848af0,0xbcc686a0),
  (0x01011010222c444a80808689f0,0xe0d89e37),
  (0x01011010222c444a80818688f0,0xe0d89e3e),
  (0x01011010222c46488081848af0,0xe0d51e3e),
  (0x01011010242a4040424c8689f0,0x1d62e533),
  (0x01011010242a40424c808689f0,0xf8c41d9b),
  (0x01011010242a40424c818688f0,0xbcc41ea0),
  (0x01011010242a40464881828cf0,0xbcc616a0),
  (0x01011010242a424c80808689f0,0xe4589e37),
  (0x01011010242a424c80818688f0,0xe0d8d63e),
  (0x01011010242a46488081828cf0,0xe0d4e63e),
  (0x01011010262840424c81848af0,0xbcc09ea0),
  (0x01011010262840444a81828cf0,0xbcc0d6a0),
  (0x010110102628424c8081848af0,0xe4551e3e),
  (0x010110102628444a8081828cf0,0xe454e63e),
  (0x01011011222c40444a808688f0,0xdcc4c59d),
  (0x01011011222c40464880848af0,0xdcc6859d),
  (0x01011011222c444a80808688f0,0xe0d89e39),
  (0x01011011222c46488080848af0,0xe0d51e39),
  (0x01011011242a40424c808688f0,0xdcc41d9d),
  (0x01011011242a40464880828cf0,0xf8c41d9d),
  (0x01011011242a424c80808688f0,0xe0d8d639),
  (0x01011011242a46488080828cf0,0xe0d4e639),
  (0x01011011262840424c80848af0,0xdcc09d9d),
  (0x01011011262840444a80828cf0,0xdcc0d59d),
  (0x010110112628424c8080848af0,0xe4551e39),
  (0x010110112628444a8080828cf0,0xe454e639),
  (0x0102020404041829516081b2cc,0x8435ee5b),
  (0x0102020404041829516081b4ca,0x80a7ee5b),
  (0x0102020404041831496081aad4,0x8427ee5b),
  (0x0102020404041831496081acd2,0x80b5ee5b),
  (0x0102020404041928506181b2cc,0x8585ee5b),
  (0x0102020404041928506181b4ca,0x8117ee5b),
  (0x0102020404041930486181aad4,0x85a1ee5b),
  (0x0102020404041930486181acd2,0x8133ee5b),
  (0x01020204040428314950819ae4,0x8507ee5b),
  (0x01020204040428314950819ce2,0x8195ee5b),
  (0x01020204040429304851819ae4,0x8531ee5b),
  (0x01020204040429304851819ce2,0x81a3ee5b),
  (0x0102020404182940516081b2cc,0x3da12e86),
  (0x0102020404182940516081b4ca,0x3da16686),
  (0x0102020404182951608081b2cc,0xc1332f05),
  (0x0102020404182951608081b4ca,0xc8172f05),
  (0x0102020404183140496081aad4,0x3d852e86),
  (0x0102020404183140496081acd2,0x3d856686),
  (0x0102020404183149608081aad4,0xc1172f05),
  (0x0102020404183149608081acd2,0xc8332f05),
  (0x0102020404192840506181b2cc,0x3d312e86),
  (0x0102020404192840506181b4ca,0x3d316686),
  (0x0102020404192850618081b2cc,0xc1a32f05),
  (0x0102020404192850618081b4ca,0xc8872f05),
  (0x0102020404193040486181aad4,0x3d072e86),
  (0x0102020404193040486181acd2,0x3d076686),
  (0x0102020404193048618081aad4,0xc1952f05),
  (0x0102020404193048618081acd2,0xc8b12f05),
  (0x01020204042831404950819ae4,0x3c352e86),
  (0x01020204042831404950819ce2,0x3c356686),
  (0x01020204042831495080819ae4,0xc0a72f05),
  (0x01020204042831495080819ce2,0xc9832f05),
  (0x01020204042930404851819ae4,0x3c272e86),
  (0x01020204042930404851819ce2,0x3c276686),
  (0x01020204042930485180819ae4,0xc0b52f05),
  (0x01020204042930485180819ce2,0xc9912f05),
  (0x0102080c1014202441468285f8,0x5cd57a5),
  (0x0102080c1014202442458186f8,0x21cd57a5),
  (0x0102080c1014202540468384f8,0x7bd54ab),
  (0x0102080c1014202640458384f8,0x1cbd54ab),
  (0x0102080c1014212440468285f8,0xccd7aa6),
  (0x0102080c1014212442448087f8,0x73bd4ad),
  (0x0102080c1014212442448186f8,0x5cd57a7),
  (0x0102080c1014222440458186f8,0xccd57a6),
  (0x0102080c1014222441448087f8,0x18bbd4ad),
  (0x0102080c1014222441448186f8,0xccd57a7),
  (0x0102080c1114212442448086f8,0x8c1d7aa9),
  (0x0102080c1114212442448284f8,0x5cd57aa),
  (0x0102080c1114222440458086f8,0x303d57a8),
  (0x0102080c1114222440468085f8,0x843d57a8),
  (0x0102080c1114222441448086f8,0x819d7aa9),
  (0x0102080c1114222441448284f8,0xccd57aa),
  (0x0102080c1114222442448184f8,0x60cd57aa),
  (0x0102080c1214212440458086f8,0x318d57a8),
  (0x0102080c1214212440468085f8,0x858d57a8),
  (0x0102080c1214212441448086f8,0x80bd7aa9),
  (0x0102080c1214212441448284f8,0xe1d57aa),
  (0x0102080c1214212442448184f8,0x621d57aa),
  (0x0102080c1214222441448184f8,0x701d57aa),
  (0x0103080c1014202440468285f8,0x65f93d2),
  (0x0103080c1014202442448186f8,0x65f93d4),
  (0x0103080c1014212442448086f8,0x845f9adc),
  (0x0103080c1014212442448284f8,0x305f9ade),
  (0x0103080c1014222440458086f8,0x80df9adb),
  (0x0103080c1014222440468085f8,0x10df9adb),
  (0x0103080c1014222441448086f8,0x80df9adc),
  (0x0103080c1014222441448284f8,0x225f9ade),
  (0x0103080c1014222442448184f8,0x65f9ade),
  (0x0104080a1012202241468285f8,0x10beb5eb),
  (0x0104080a1012202242458186f8,0x80beb5eb),
  (0x0104080a1012212240468285f8,0x1cbd2aac),
  (0x0202020404041829516081b2cc,0x9cbb92d),
  (0x0202020404041829516081b4ca,0xd59b92d),
  (0x0202020404041831496081aad4,0x9d9b92d),
  (0x0202020404041831496081acd2,0xd4bb92d),
  (0x0202020404041928506181b2cc,0xa3bb92d),
  (0x0202020404041928506181b4ca,0xea9b92d),
  (0x0202020404041930486181aad4,0xa57b92d),
  (0x0202020404041930486181acd2,0xec5b92d),
  (0x02020204040428314950819ae4,0xab9b92d),
  (0x02020204040428314950819ce2,0xe2bb92d),
  (0x02020204040429304851819ae4,0xac7b92d),
  (0x02020204040429304851819ce2,0xe55b92d),
  (0x0202040404041829516081b2cc,0xd59f11f),
  (0x0202040404041829516081b4ca,0x9cbf11f),
  (0x0202040404041831496081aad4,0xd4bf11f),
  (0x0202040404041831496081acd2,0x9d9f11f),
  (0x0202040404041928506181b2cc,0xea9f11f),
  (0x0202040404041928506181b4ca,0xa3bf11f),
  (0x0202040404041930486181aad4,0xec5f11f),
  (0x0202040404041930486181acd2,0xa57f11f),
  (0x02020404040428314950819ae4,0xe2bf11f),
  (0x02020404040428314950819ce2,0xab9f11f),
  (0x02020404040429304851819ae4,0xe55f11f),
  (0x02020404040429304851819ce2,0xac7f11f),
  (0x0202040404182940516081b2cc,0x1a35e959),
  (0x0202040404182940516081b4ca,0x1a33ea49),
  (0x0202040404182951608081b2cc,0xc817ec4a),
  (0x0202040404182951608081b4ca,0xc133ec4a),
  (0x0202040404183140496081aad4,0x1a27e959),
  (0x0202040404183140496081acd2,0x1a17ea49),
  (0x0202040404183149608081aad4,0xc833ec4a),
  (0x0202040404183149608081acd2,0xc117ec4a),
  (0x0202040404192840506181b2cc,0x19c5e959),
  (0x0202040404192840506181b4ca,0x19c3ea49),
  (0x0202040404192850618081b2cc,0xc887ec4a),
  (0x0202040404192850618081b4ca,0xc1a3ec4a),
  (0x0202040404193040486181aad4,0x19a9e959),
  (0x0202040404193040486181acd2,0x1999ea49),
  (0x0202040404193048618081aad4,0xc8b1ec4a),
  (0x0202040404193048618081acd2,0xc195ec4a),
  (0x02020404042831404950819ae4,0x1947e959),
  (0x02020404042831404950819ce2,0x18c7ea49),
  (0x02020404042831495080819ae4,0xc983ec4a),
  (0x02020404042831495080819ce2,0xc0a7ec4a),
  (0x02020404042930404851819ae4,0x1939e959),
  (0x02020404042930404851819ce2,0x18b9ea49),
  (0x02020404042930485180819ae4,0xc991ec4a),
  (0x02020404042930485180819ce2,0xc0b5ec4a),
  (0x0202040409112048506181b8c6,0x1796a6ec),
  (0x0202040418202940516081b2cc,0x1f232b03),
  (0x0202040418202940516081b4ca,0x1b952b03),
  (0x0202040418203140496081aad4,0x1f152b03),
  (0x0202040418203140496081acd2,0x1ba32b03),
  (0x0202040418294040516081b2cc,0x1e33aa4f),
  (0x0202040418294040516081b4ca,0x1e33724f),
  (0x0202040418294051608081b2cc,0xf8856389),
  (0x0202040418294051608081b4ca,0xf8852b89),
  (0x0202040418295160808081b2cc,0xe1337435),
  (0x0202040418295160808081b4ca,0xe8177435),
  (0x0202040418314040496081aad4,0x1e17aa4f),
  (0x0202040418314040496081acd2,0x1e17724f),
  (0x0202040418314049608081aad4,0xf8a16389),
  (0x0202040418314049608081acd2,0xf8a12b89),
  (0x0202040418314960808081aad4,0xe1177435),
  (0x0202040418314960808081acd2,0xe8337435),
  (0x0202040419202840506181b2cc,0x1f232b84),
  (0x0202040419202840506181b4ca,0x1b952b84),
  (0x0202040419203040486181aad4,0x1f152b84),
  (0x0202040419203040486181acd2,0x1ba32b84),
  (0x0202040419284040506181b2cc,0x1dc3aa4f),
  (0x0202040419284040506181b4ca,0x1dc3724f),
  (0x0202040419284050618081b2cc,0xf8156389),
  (0x0202040419284050618081b4ca,0xf8152b89),
  (0x0202040419285061808081b2cc,0xe1a37435),
  (0x0202040419285061808081b4ca,0xe8877435),
  (0x0202040419304040486181aad4,0x1d99aa4f),
  (0x0202040419304040486181acd2,0x1d99724f),
  (0x0202040419304048618081aad4,0xf8236389),
  (0x0202040419304048618081acd2,0xf8232b89),
  (0x0202040419304861808081aad4,0xe1957435),
  (0x0202040419304861808081acd2,0xe8b17435),
  (0x02020404202831404950819ae4,0x3ba76094),
  (0x02020404202831404950819ce2,0x3ba72894),
  (0x02020404202930404851819ae4,0x3bb56094),
  (0x02020404202930404851819ce2,0x3bb52894),
  (0x02020404283140404950819ae4,0x1cc7aa4f),
  (0x02020404283140404950819ce2,0x1cc7724f),
  (0x02020404283140495080819ae4,0xf9116389),
  (0x02020404283140495080819ce2,0xf9112b89),
  (0x02020404283149508080819ae4,0xe0a77435),
  (0x02020404283149508080819ce2,0xe9837435),
  (0x02020404293040404851819ae4,0x1cb9aa4f),
  (0x02020404293040404851819ce2,0x1cb9724f),
  (0x02020404293040485180819ae4,0xf9036389),
  (0x02020404293040485180819ce2,0xf9032b89),
  (0x02020404293048518080819ae4,0xe0b57435),
  (0x02020404293048518080819ce2,0xe9917435),
  (0x020208091011212441448186f8,0x65ed6d7),
  (0x0202080c1014212441448186f8,0x65f93d9),
  (0x0202080c1114212441448086f8,0x5df94e1),
  (0x0203080c1014202441448186f8,0x65f9ad3),
  (0x0203080c1014212441448086f8,0x65f93dd),
  (0x020408081010212642458384f8,0x4ccbb893),
  (0x020408081010212643448285f8,0x68cbb893),
  (0x020408081010222541468384f8,0x45cbb893),
  (0x020408081010222543448186f8,0x29cbb893),
  (0x020408081010232441468285f8,0x654bb893),
  (0x020408081010232442458186f8,0x29cbf093),
  (0x020408091011212241448186f8,0x73aa7ae),
  (0x020408091011212441428186f8,0x18baa7ae),
  (0x0304080c10102020454a8689f0,0x65dd300),
  (0x0304080c101020204649858af0,0x225dd300),
  (0x0308080c10102020454a8689f0,0x6ef1a31),
  (0x0308080c101020204649858af0,0x6ef1331),
  (0x03080c1010202020454a8689f0,0x7dd1a40),
  (0x03080c10102020204649858af0,0x7dd1340),
  (0x03080c10102020454a808689f0,0xe65cc29a),
  (0x03080c10102020464980858af0,0xe65cd09a),
  (0x030c101010202020454a8689f0,0x774e528),
  (0x030c1010102020204649858af0,0x774ec28),
  (0x030c101020202020454a8689f0,0x7e4e518),
  (0x030c1010202020204649858af0,0x7e4ec18),
  (0x030c1010202020454a808689f0,0xd3d05a66),
  (0x030c1010202020464980858af0,0xd3d05366),
  (0x030c1010202040454a808689f0,0xde505310),
  (0x030c1010202040464980858af0,0xde505a10),
  (0x030c10102020454a80808689f0,0xf2e05a5f),
  (0x030c1010202046498080858af0,0xf2e0535f),
  (0x040408081010212241428083fc,0x80ddd3af),
  (0x040408081010212241428182fc,0x65dd3b0),
  (0x040408081010212642458384f8,0x81ddca50),
  (0x040408081010212643448285f8,0x11ddca50),
  (0x040408081010222541468384f8,0x8c5dca50),
  (0x040408081010222543448186f8,0x11ddd150),
  (0x040408081010232441468285f8,0xe5dca50),
  (0x040408081010232442458186f8,0x625dca50),
  (0x040408081011202241428083fc,0x21ddd4b1),
  (0x040408081011202241428182fc,0x5ddd4b2),
  (0x040408081012202141428083fc,0x22bdd4b1),
  (0x040408081012202141428182fc,0x6bdd4b2),
  (0x040408081012212241428083fc,0x60dde2b6),
  (0x040408081012212241428182fc,0x5dde2b7),
  (0x040408081112212241428083fc,0xa0addcc0),
  (0x040408081112212241428182fc,0x55ddcc1),
  (0x040408091011202240428083fc,0x5cdd5b3),
  (0x040408091011202240428182fc,0x5cdd5b4),
  (0x040408091012202140428083fc,0x63dd5b3),
  (0x040408091012202140428182fc,0x63dd5b4),
  (0x040408091012202240418083fc,0x10bdd5b3),
  (0x040408091012202240418182fc,0x10bdd5b4),
  (0x040408091012202241428083fc,0x2267eab8),
  (0x040408091012202241428182fc,0x667eab9),
  (0x040408091012212241428083fc,0x40cdddc2),
  (0x040408091012212241428182fc,0x54dddc3),
  (0x0404080a1011202140428083fc,0x667d5b3),
  (0x0404080a1011202140428182fc,0x667d5b4),
  (0x0404080a1011202240418083fc,0x10e7d5b3),
  (0x0404080a1011202240418182fc,0x10e7d5b4),
  (0x0404080a1011202241428083fc,0x223deab8),
  (0x0404080a1011202241428182fc,0x63deab9),
  (0x0404080a1011212241428083fc,0x40e9ddc2),
  (0x0404080a1011212241428182fc,0x569ddc3),
  (0x0404080a1012202140418083fc,0x1317d5b3),
  (0x0404080a1012202140418182fc,0x1317d5b4),
  (0x0404080a1012202141428083fc,0x21cdeab8),
  (0x0404080a1012202141428182fc,0x5cdeab9),
  (0x0404080a1012212241428083fc,0x60cdeabc),
  (0x0404080a1012212241428182fc,0x5cdeabd),
  (0x040508091011202240428082fc,0x5cbd6b5),
  (0x040508091012202140428082fc,0x63bd6b5),
  (0x040508091012202240418082fc,0x10bbd6b5),
  (0x040508091012202240428081fc,0x80bbd6b5),
  (0x040508091012202240428083fc,0x12f2f2ba),
  (0x040508091012202240428182fc,0x12f2f2bb),
  (0x040508091012202241428083fc,0x214bdec4),
  (0x040508091012202241428182fc,0x54bdec5),
  (0x0405080a10102020434c8689f0,0x65dd381),
  (0x0405080a101020204649838cf0,0x225dd381),
  (0x0405080a1011202140428082fc,0x657d6b5),
  (0x0405080a1011202240418082fc,0x10d7d6b5),
  (0x0405080a1011202240428081fc,0x80d7d6b5),
  (0x0405080a1011202240428083fc,0x129ef2ba),
  (0x0405080a1011202240428182fc,0x129ef2bb),
  (0x0405080a1011202241428083fc,0x2159dec4),
  (0x0405080a1011202241428182fc,0x559dec5),
  (0x0405080a1012202140418082fc,0x1297d6b5),
  (0x0405080a1012202140428081fc,0x8297d6b5),
  (0x0405080a1012202140428083fc,0x10def2ba),
  (0x0405080a1012202140428182fc,0x10def2bb),
  (0x0405080a1012202141428083fc,0x22a9dec4),
  (0x0405080a1012202141428182fc,0x6a9dec5),
  (0x0405080a1012202240418081fc,0x9417d6b5),
  (0x0405080a1012202240418083fc,0x65ef2ba),
  (0x0405080a1012202240418182fc,0x65ef2bb),
  (0x0405080a1012202241428083fc,0x225ef2be),
  (0x0405080a1012202241428182fc,0x65ef2bf),
  (0x0406080910102020434c858af0,0x65dda81),
  (0x0406080910102020454a838cf0,0x225dda81),
  (0x040608091011202140428082fc,0x65ed6b5),
  (0x040608091011202240418082fc,0x10ded6b5),
  (0x040608091011202240428081fc,0x80ded6b5),
  (0x040608091011202240428083fc,0x1297f2ba),
  (0x040608091011202240428182fc,0x1297f2bb),
  (0x040608091011202241428083fc,0x215f1ec4),
  (0x040608091011202241428182fc,0x55f1ec5),
  (0x040608091012202140418082fc,0x129ed6b5),
  (0x040608091012202140428081fc,0x829ed6b5),
  (0x040608091012202140428083fc,0x10d7f2ba),
  (0x040608091012202140428182fc,0x10d7f2bb),
  (0x040608091012202141428083fc,0x22af1ec4),
  (0x040608091012202141428182fc,0x6af1ec5),
  (0x040608091012202240418081fc,0x941ed6b5),
  (0x040608091012202240418083fc,0x657f2ba),
  (0x040608091012202240418182fc,0x657f2bb),
  (0x040608091012202241428083fc,0x2257f2be),
  (0x040608091012202241428182fc,0x657f2bf),
  (0x0406080a1011202140418082fc,0x12f2d6b5),
  (0x0406080a1011202140428081fc,0x82f2d6b5),
  (0x0406080a1011202140428083fc,0x10bbf2ba),
  (0x0406080a1011202140428182fc,0x10bbf2bb),
  (0x0406080a1011202141428083fc,0x22f51ec4),
  (0x0406080a1011202141428182fc,0x6f51ec5),
  (0x0406080a1011202240418081fc,0x9472d6b5),
  (0x0406080a1011202240418083fc,0x63bf2ba),
  (0x0406080a1011202240418182fc,0x63bf2bb),
  (0x0406080a1011202241428083fc,0x223bf2be),
  (0x0406080a1011202241428182fc,0x63bf2bf),
  (0x0406080a1012202140418081fc,0x9782d6b5),
  (0x0406080a1012202140418083fc,0x5cbf2ba),
  (0x0406080a1012202140418182fc,0x5cbf2bb),
  (0x0406080a1012202141428083fc,0x21cbf2be),
  (0x0406080a1012202141428182fc,0x5cbf2bf),
  (0x040808101010212642458384f8,0x81fb8a5a),
  (0x040808101010212643448285f8,0x11fb8a5a),
  (0x040808101010222541468384f8,0x8c7b8a5a),
  (0x040808101010222543448186f8,0x11fb915a),
  (0x040808101010232441468285f8,0xe7b8a5a),
  (0x040808101010232442458186f8,0x627b8a5a),
  (0x040808101021264245808384f8,0xc0cbd301),
  (0x040808101021264344808285f8,0xe44b9a82),
  (0x040808101022254146808384f8,0xc44bd301),
  (0x040808101022254344808186f8,0xe44b9382),
  (0x040808101023244146808285f8,0xe0cb9a82),
  (0x040808101023244245808186f8,0xe0cb9382),
  (0x0508080a10102020434c8689f0,0x22eea331),
  (0x0508080a101020204649838cf0,0x6eea331),
  (0x05080a1010202020434c8689f0,0x23dca340),
  (0x05080a10102020204649838cf0,0x7dca340),
  (0x05080a10102020434c808689f0,0xe65c1a9a),
  (0x05080a10102020464980838cf0,0xe65c989a),
  (0x050a101010202020434c8689f0,0x7751d28),
  (0x050a1010102020204649838cf0,0x23751d28),
  (0x050a101020202020434c8689f0,0x7e51d18),
  (0x050a1010202020204649838cf0,0x23e51d18),
  (0x050a1010202020434c808689f0,0xd3d0ca66),
  (0x050a1010202020464980838cf0,0xd3d08b66),
  (0x050a1010202040434c808689f0,0xde508b10),
  (0x050a1010202040464980838cf0,0xfa508b10),
  (0x050a10102020434c80808689f0,0xf2e0ca5f),
  (0x050a1010202046498080838cf0,0xf2e08b5f),
  (0x0608080910102020434c858af0,0x22ee9c31),
  (0x0608080910102020454a838cf0,0x6ee9c31),
  (0x0608091010202020434c858af0,0x23dc9c40),
  (0x0608091010202020454a838cf0,0x7dc9c40),
  (0x06080910102020434c80858af0,0xe65c139a),
  (0x06080910102020454a80838cf0,0xe65c839a),
  (0x0609101010202020434c858af0,0x7752b28),
  (0x0609101010202020454a838cf0,0x23752b28),
  (0x0609101020202020434c858af0,0x7e52b18),
  (0x0609101020202020454a838cf0,0x23e52b18),
  (0x06091010202020434c80858af0,0xd3d0d166),
  (0x06091010202020454a80838cf0,0xd3d09966),
  (0x06091010202040434c80858af0,0xde509910),
  (0x06091010202040454a80838cf0,0xfa509910),
  (0x060910102020434c8080858af0,0xf2e0d15f),
  (0x060910102020454a8080838cf0,0xf2e0995f),
  (0x080808101010212642458384f8,0xaee5c2c),
  (0x080808101010212643448285f8,0x42ee5c2c),
  (0x080808101010222541468384f8,0x156e5c2c),
  (0x080808101010222543448186f8,0xa16e5c2c),
  (0x080808101010232441468285f8,0x546e5c2c),
  (0x080808101010232442458186f8,0xaef192c),
  (0x080810101010212642458384f8,0xafc5c1e),
  (0x080810101010212643448285f8,0x42fc5c1e),
  (0x080810101010222541468384f8,0x157c5c1e),
  (0x080810101010222543448186f8,0xa17c5c1e),
  (0x080810101010232441468285f8,0x547c5c1e),
  (0x080810101010232442458186f8,0xafd191e),
  (0x080810101021264245808384f8,0xc0fb1347),
  (0x080810101021264344808285f8,0xc0faa347),
  (0x080810101022254146808384f8,0xc0fb1a47),
  (0x080810101022254344808186f8,0xc0fa9c47),
  (0x080810101023244146808285f8,0xc47aa347),
  (0x080810101023244245808186f8,0xc47a9c47),
  (0x080810102122244142448087f8,0x17285fed),
  (0x080810102126404245808384f8,0xdcca9899),
  (0x080810102126404344808285f8,0xdccad099),
  (0x080810102126424580808384f8,0xe0dd1332),
  (0x080810102126434480808285f8,0xe0dca332),
  (0x080810102225404146808384f8,0xdcca8399),
  (0x080810102225404344808186f8,0xf8ca8399),
  (0x080810102225414680808384f8,0xe0dd1a32),
  (0x080810102225434480808186f8,0xe0dc9c32),
  (0x080810102324404146808285f8,0xdcca1399),
  (0x080810102324404245808186f8,0xdcca1a99),
  (0x080810102324414680808285f8,0xe45ca332),
  (0x080810102324424580808186f8,0xe45c9c32)
]

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactSearch -/
section
namespace Erdos19.EightSearch.Compact

/-- Weights encode the valence of each of the 256 possible point types.
The final witness test compares all thirteen columns exactly. -/
private def weights : Array Nat := #[1,16,16,256,16,256,256,4096,16,256,256,4096,256,4096,4096,65536,16,256,256,4096,256,4096,4096,65536,256,4096,4096,65536,4096,65536,65536,1048576,16,256,256,4096,256,4096,4096,65536,256,4096,4096,65536,4096,65536,65536,1048576,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,16,256,256,4096,256,4096,4096,65536,256,4096,4096,65536,4096,65536,65536,1048576,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,4096,65536,65536,1048576,65536,1048576,1048576,16777216,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,16,256,256,4096,256,4096,4096,65536,256,4096,4096,65536,4096,65536,65536,1048576,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,4096,65536,65536,1048576,65536,1048576,1048576,16777216,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,4096,65536,65536,1048576,65536,1048576,1048576,16777216,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,4096,65536,65536,1048576,65536,1048576,1048576,16777216,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,1048576,16777216,16777216,268435456,16777216,268435456,268435456,4294967296]

def featureOrder (form : List Nat) : List Nat :=
  let prepared:=form.map fun m => (m,weights[m]!)
  let scores:=((List.range 8).map fun i =>
    prepared.foldl (fun acc p => if p.1.testBit i then acc+p.2 else acc) 0).toArray
  (List.range 8).mergeSort fun i j =>
    if scores[i]! != scores[j]! then scores[i]!<scores[j]! else i≤j

def changeBits (order : List Nat) (m : Nat) : Nat :=
  let rec visit (xs : List Nat) (bit value : Nat) : Nat :=
    match xs with
    | [] => value
    | k::ks => visit ks (2*bit) (if m.testBit k then value+bit else value)
  visit order 1 0

def columnKey (form order : List Nat) : Nat :=
  (sortColumns (form.map (changeBits order))).foldl (fun acc v => acc*256+v) 0

def lookup (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,lo,hi =>
    if lo<hi then
      let mid:=(lo+hi)/2
      let entry:=entries[mid]!
      if key=entry.1 then some entry.2
      else if key<entry.1 then lookup key fuel lo mid
      else lookup key fuel (mid+1) hi
    else none

def recovered (form : List Nat) : Option Nat := do
  let order:=featureOrder form
  let normalized ← lookup (columnKey form order) 12 0 entries.size
  let rows:=unpackOrder normalized
  let mut result:=normalized%256
  for i in List.range 8 do
    result:=result+rows[order.idxOf i]!*(2^(8+3*i))
  return result

def formGood (form : List Nat) : Bool :=
  match recovered form with
  | none => false
  | some tag => witnessOK catalogue form tag

def baseGood (base : List Nat × List Nat) : Bool :=
  (eightForms base.1 base.2).all formGood

theorem form_sound {form : List Nat} (ok : formGood form=true) :
    ∃ idx masks order,catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm form := by
  cases val : recovered form with
  | none => simp [formGood,val] at ok
  | some tag =>
    have pass : witnessOK catalogue form tag=true := by simpa only [formGood,val] using ok
    obtain ⟨m,o,mem,per,cols⟩:=witness_sound pass
    exact ⟨tag%256,m,o,mem,per,cols⟩

def shard (i : Nat) := (viableBases.drop (16*i)).take 16

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart00 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check0 : (shard 0).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check1 : (shard 1).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check2 : (shard 2).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check3 : (shard 3).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart01 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check4 : (shard 4).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check5 : (shard 5).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check6 : (shard 6).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check7 : (shard 7).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart02 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check8 : (shard 8).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check9 : (shard 9).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check10 : (shard 10).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check11 : (shard 11).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart03 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check12 : (shard 12).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check13 : (shard 13).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check14 : (shard 14).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check15 : (shard 15).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart04 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check16 : (shard 16).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check17 : (shard 17).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check18 : (shard 18).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check19 : (shard 19).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart05 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check20 : (shard 20).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check21 : (shard 21).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check22 : (shard 22).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check23 : (shard 23).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart06 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check24 : (shard 24).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check25 : (shard 25).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check26 : (shard 26).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check27 : (shard 27).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart07 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check28 : (shard 28).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check29 : (shard 29).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check30 : (shard 30).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check31 : (shard 31).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart08 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check32 : (shard 32).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check33 : (shard 33).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check34 : (shard 34).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check35 : (shard 35).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart09 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check36 : (shard 36).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check37 : (shard 37).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check38 : (shard 38).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check39 : (shard 39).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart10 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check40 : (shard 40).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check41 : (shard 41).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check42 : (shard 42).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check43 : (shard 43).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart11 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check44 : (shard 44).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check45 : (shard 45).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check46 : (shard 46).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check47 : (shard 47).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart12 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check48 : (shard 48).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check49 : (shard 49).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check50 : (shard 50).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check51 : (shard 51).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart13 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check52 : (shard 52).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check53 : (shard 53).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check54 : (shard 54).all baseGood=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check55 : (shard 55).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactPart14 -/
section
namespace Erdos19.EightSearch.Compact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check56 : (shard 56).all baseGood=true := by decide +kernel

end Erdos19.EightSearch.Compact
end

/- Source module EightCompactAll -/
section
namespace Erdos19.EightSearch
namespace Compact

private def slices : List (List (List Nat × List Nat)) := [shard 0,shard 1,shard 2,shard 3,shard 4,shard 5,shard 6,shard 7,shard 8,shard 9,shard 10,shard 11,shard 12,shard 13,shard 14,shard 15,shard 16,shard 17,shard 18,shard 19,shard 20,shard 21,shard 22,shard 23,shard 24,shard 25,shard 26,shard 27,shard 28,shard 29,shard 30,shard 31,shard 32,shard 33,shard 34,shard 35,shard 36,shard 37,shard 38,shard 39,shard 40,shard 41,shard 42,shard 43,shard 44,shard 45,shard 46,shard 47,shard 48,shard 49,shard 50,shard 51,shard 52,shard 53,shard 54,shard 55,shard 56]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem slices_cover : slices.flatten=viableBases := by decide +kernel

private theorem flatten_all {α : Type} (rows : List (List α)) (p : α → Bool) :
    rows.flatten.all p=rows.all (fun xs => xs.all p) := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [List.flatten_cons,List.all_append,List.all_cons,ih]

set_option maxRecDepth 10000 in
theorem all_checked : viableBases.all baseGood=true := by
  rw [←slices_cover,flatten_all]
  simp only [slices,List.all_cons,List.all_nil,check0,check1,check2,check3,check4,check5,check6,check7,check8,check9,check10,check11,check12,check13,check14,check15,check16,check17,check18,check19,check20,check21,check22,check23,check24,check25,check26,check27,check28,check29,check30,check31,check32,check33,check34,check35,check36,check37,check38,check39,check40,check41,check42,check43,check44,check45,check46,check47,check48,check49,check50,check51,check52,check53,check54,check55,check56,Bool.true_and]

end Compact

/-- The exact key dictionary reconstructs a valid catalogue witness for every
admissible marked input, with no per-input permutation table. -/
theorem every_eighth_form_classified (core counts : List Nat) (viable : (core,counts)∈viableBases)
    (form : List Nat) (visited : form∈eightForms core counts) :
    ∃ idx masks order,catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm form := by
  have b:=List.all_eq_true.mp Compact.all_checked (core,counts) viable
  exact Compact.form_sound (List.all_eq_true.mp b form visited)

end Erdos19.EightSearch
end

/- Source module EightRegisteredModels -/
section
namespace Erdos19.EightSearch
open E19Seven

/-- Geometric coverage and the finite Lean witnesses together give an actual
point-column permutation to one of the original eight-row models. -/
theorem registered_eight_models (points : List Nat) (inc : Nat → Nat → Bool)
    (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<8 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (full : ∀ p∈points,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP (inc 6))+
      cost (points.countP (inc 7))≤23) :
    ∃ idx masks order,catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm (points.map (eightMask inc)) := by
  obtain ⟨core,counts,viable,form,mem,actual⟩:=
    registered_eight_forms points inc distinct thirteen meet linear sizes full budget
  obtain ⟨idx,masks,order,catalogued,relabelled,aligned⟩:=
    every_eighth_form_classified core counts viable form mem
  exact ⟨idx,masks,order,catalogued,relabelled,aligned.trans actual⟩

end Erdos19.EightSearch
end

/- Source module E19Packed -/
section
/- Store one hexadecimal digit per color in the order of the large lines followed
by the remaining unordered vertex pairs. The kernel checks the decoded rows. -/
namespace E19Packed

def keys (masks : List Nat) : List Nat :=
  masks ++ (List.range 13).flatMap fun i => ((List.range i).map fun j => 2^i + 2^j).filter fun edge =>
    !(masks.any fun m => (m &&& edge) == edge)

def unpack : List Nat → Nat → List (Nat × Nat)
  | [],_ => []
  | m :: ms,code => (m,code % 16) :: unpack ms (code / 16)

def tableOK (limit : Nat) (large : List Nat) (table : List (Nat × Nat)) : Bool :=
  let rows := table.map Prod.fst
  let present := large.all (fun m => rows.contains m)
  let pairs := (List.range 13).all fun i => (List.range i).all fun j =>
    let edge := 2^i + 2^j
    large.any (fun m => (m &&& edge) == edge) || rows.contains edge
  let valid := table.all fun a => decide (a.2 < limit) && table.all fun b =>
    a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0
  present && pairs && valid

def good (limit : Nat) (entry : List Nat × Nat) : Bool :=
  tableOK limit entry.1 (unpack (keys entry.1) entry.2)

def sixSeven : List (List Nat × Nat) := [
  ([31,225,290,548,1064,2096],0x91453a02867b0186374b25786a29302769a8a943169574b258543210),
  ([37,25,22,42,76,112,3968],0x543217ba98606873129a68573292184768467953572639a4180321045),
  ([69,41,38,74,140,240,3840],0x43219ba68750538716a98175694a195478367623549862928170032145),
  ([7,2072,648,592,1168,2272,3840],0xb8a59746032143857694a357624603897a6516a38a1527142891032450),
  ([2051,81,74,146,2076,2272,3840],0x43b9a750261849167582658394711832476538037a04962a0215043),
  ([131,2057,74,2066,156,2272,3840],0x43a9b6528170545261798289436173785a426923763041890103425),
  ([131,81,74,2066,156,2272,3840],0x3591b627a48065428a6437934612758925386479478031120102356),
  ([131,73,42,82,156,2272,3840],0x2386b794a5016745396421785495163722a35894727609180103246),
  ([69,41,2177,2120,142,240,3840],0x3b5a1480927675645621a8378a92671348675321915846980301245),
  ([2065,641,592,1168,30,2272,3840],0xa0b235946178159875316628319368750964346a542817924002153),
  ([7,2072,304,592,1168,2272,3840],0xb987654a03214836832575a79643465a81a92217ab6357168491043250),
  ([2051,38,74,146,2076,2272,3840],0x4523ba798610134628797b5439689817542603407136a2750215403),
  ([131,38,74,2066,156,2272,3840],0x3b98a564120765442538761638574122a49517668072a8390102435),
  ([2065,304,592,1168,30,2272,3840],0xb740a125983627686421a67a980736428519276453a591375003214),
  ([19,37,73,2177,142,240,3840],0x2ba19038465787654335972a8684659b725749682a1681130201354),
  ([2051,304,592,1168,2076,2272,3840],0x40a8b56713293487618769154091563a07269a5280a274482105433),
  ([19,304,592,1168,2076,2272,3840],0xb32065914a789474098a86a039428765312768a3751251461025430),
  ([11,304,592,1168,2076,2272,3840],0xb3a5796041825a7ab82932059742870616a86315597461401025433),
  ([35,304,592,1168,2076,2272,3840],0xb986a4013275876725386a74903087245109185a966246a31204351),
  ([2051,648,592,1168,2076,2272,3840],0x4867b2a139054916a7058a80346a193205796728546278412105343),
  ([11,1096,648,1168,2076,2272,3840],0xa9251860b734b62648658073b237649a98213a94981765511023450),
  ([11,648,592,1168,2076,2272,3840],0xa693b2501487b4598702704a248796508196a781432665911024353),
  ([7,1096,648,1168,2076,2272,3840],0x7624ba510839a8709a6975842389765041689216134203651025347),
  ([7,1096,648,592,1168,2272,3840],0xba9687540321527388249658323907854a159a613472869716a1032450),
  ([137,81,74,146,2076,2272,3840],0x34560b7a89125495126378316894277485329167045398060214035),
  ([81,74,2057,2066,156,2272,3840],0x47659b02a3815835419264239715826473819737862976400103245),
  ([73,49,42,82,156,2272,3840],0x2841b659a30776543543a127632a587616792345882861a90103245),
  ([69,41,2084,2120,142,240,3840],0x3985ba671420765465243a7849a5623721984763148a91290302156),
  ([131,644,2068,1092,1176,2272,3840],0x7631ba0982453a979a4627813947685205175913863024760213450),
  ([19,2068,1092,644,1176,2272,3840],0x4ba85260319763a389697420754692036838a117852015761023454),
  ([11,2068,1092,644,1176,2272,3840],0xa3659b4712089876a9724590497038621a862598153310761023454),
  ([7,2068,1092,644,1176,2272,3840],0xab15480926379b438959640a9348701678769028765411532103452),
  ([1027,1092,2068,592,1176,2272,3840],0x1ba5328609478a535470188170963476947656a922a253812013450),
  ([19,1092,644,592,1176,2272,3840],0x7b05a1498623359643a7249a6294783048376a67850109521025341),
  ([259,2068,1092,592,1176,2272,3840],0xb1a3650798244396ab8560414791a69752964328762758132103450),
  ([131,2068,1092,592,1176,2272,3840],0xb7a1853026949419a546812936a24857908a4501876763320213450),
  ([19,2068,1092,592,1176,2272,3840],0xba235147096883989535708a627a98544a157636a12143271024350),
  ([11,2068,1092,592,1176,2272,3840],0x7ba0328456193a8385654092856972439541761972a678311023450),
  ([7,2068,1092,592,1176,2272,3840],0x3b4a9701628597b8137516a83067814985a52624397647322103450),
  ([2051,2068,304,592,1176,2272,3840],0xa7b0265198433863a139168759647a7967a35a02462258192104350),
  ([131,2068,304,592,1176,2272,3840],0x725b831049a639a85374769218416729a7605a08762850410214353),
  ([35,2068,304,592,1176,2272,3840],0xba63749125083a78439650892460427aa4176156762159801203543),
  ([19,2068,304,592,1176,2272,3840],0x7ba053819426a9886043650382928a548a77165421a631791024350),
  ([11,2068,304,592,1176,2272,3840],0xb8345960a7124283945a6502898276053a458768a47611901024353),
  ([7,2068,304,592,1176,2272,3840],0x9a04683b125768a169245827611086728ab95367419933453204510),
  ([7,328,304,592,1176,2272,3840],0xba5987460321564393654b71369847162531622975a878a42014350),
  ([7,1064,584,560,1104,2144,3968],0x4ab5310762898932a6584379438a12826719476387609a55410541230),
  ([161,194,324,584,1104,2144,3968],0xb71a802935648524a418a35a68264239ba4679a063100789750354121),
  ([49,194,324,584,1104,2144,3968],0x13ba60892475a48932b15a179643154942938676a653a810720543210)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixSeven_checked : sixSeven.all (good 12) = true := by decide +kernel

end E19Packed
end

/- Source module E19FastPacked -/
section
/- Check the used vertices of each color once per line. -/
namespace E19Packed.Fast

abbrev Row := Nat × Nat
def mark (used : Nat → Nat) (a : Row) (c : Nat) :=
  if c = a.2 then used c ||| a.1 else used c

def scan (limit : Nat) : List Row → (Nat → Nat) → Bool
  | [],_ => true
  | a :: xs,used =>
    decide (a.2 < limit) && ((used a.2 &&& a.1) == 0) && scan limit xs (mark used a)

theorem scan_spec (limit : Nat) (xs : List Row) (used : Nat → Nat)
    (ok : scan limit xs used = true) :
    (∀ a ∈ xs, a.2 < limit ∧ (used a.2 &&& a.1) = 0) ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a.2 = b.2 → a.1 ≠ b.1 → (a.1 &&& b.1) = 0) := by
  induction xs generalizing used with
  | nil => simp
  | cons a xs ih =>
    have allFacts : a.2 < limit ∧ (used a.2 &&& a.1) = 0 ∧ scan limit xs (mark used a) = true := by
      simpa only [scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using ok
    obtain ⟨bounds,conflicts⟩ := ih (mark used a) allFacts.2.2
    have splitMask (b : Row) (hb : b ∈ xs) (same : b.2 = a.2) :
        (used b.2 &&& b.1) = 0 ∧ (a.1 &&& b.1) = 0 := by
      have previously := (bounds b hb).2
      change (mark used a b.2 &&& b.1) = 0 at previously
      rw [mark,if_pos same,Nat.and_or_distrib_right] at previously
      exact Nat.or_eq_zero_iff.mp previously
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with eq | rest
      · subst b
        exact ⟨allFacts.1,allFacts.2.1⟩
      · refine ⟨(bounds b rest).1,?_⟩
        by_cases same : b.2 = a.2
        · exact (splitMask b rest same).1
        · simpa only [mark,if_neg same] using (bounds b rest).2
    · intro b hb c hc same diff
      rcases List.mem_cons.mp hb with eq | restB
      · subst b
        rcases List.mem_cons.mp hc with eq | restC
        · subst c
          exact (diff rfl).elim
        · exact (splitMask c restC same.symm).2
      · rcases List.mem_cons.mp hc with eq | restC
        · subst c
          rw [Nat.and_comm]
          exact (splitMask b restB same).2
        · exact conflicts b restB c restC same diff

def quick (limit : Nat) (r : List Nat × Nat) : Bool :=
  scan limit (unpack (keys r.1) r.2) (fun _ => 0)

private theorem unpack_keys (ks : List Nat) (code : Nat) : (unpack ks code).map Prod.fst = ks := by
  induction ks generalizing code with
  | nil => rfl
  | cons a rest ih => simp only [unpack,List.map_cons,ih]

theorem quick_sound (limit : Nat) (r : List Nat × Nat) (ok : quick limit r = true) :
    good limit r = true := by
  let rows := unpack (keys r.1) r.2
  obtain ⟨bound,pairwise⟩ := scan_spec limit rows (fun _ => 0) ok
  have rowKeys : rows.map Prod.fst = keys r.1 := unpack_keys _ _
  have present : r.1.all (fun m => (rows.map Prod.fst).contains m) = true := by
    apply List.all_eq_true.mpr
    intro m hm
    apply List.contains_iff_mem.mpr
    rw [rowKeys]
    exact List.mem_append_left _ hm
  have pairs : (List.range 13).all (fun i => (List.range i).all fun j =>
      let edge := 2^i + 2^j
      r.1.any (fun m => (m &&& edge) == edge) || (rows.map Prod.fst).contains edge) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    let edge := 2^i + 2^j
    by_cases inside : r.1.any (fun m => (m &&& edge) == edge) = true
    · exact Bool.or_eq_true_iff.mpr (Or.inl inside)
    · apply Bool.or_eq_true_iff.mpr
      right
      apply List.contains_iff_mem.mpr
      rw [rowKeys]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨i,hi,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,hj,rfl⟩,?_⟩⟩
      simpa only [Bool.not_eq_true'] using (Bool.eq_false_iff.mpr inside)
  have valid : rows.all (fun a => decide (a.2 < limit) && rows.all fun b =>
      a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (bound a ha).1,List.all_eq_true.mpr ?_⟩
    intro b hb
    by_cases sameMask : a.1 = b.1
    · simp [sameMask]
    · by_cases sameColor : a.2 = b.2
      · simp [sameColor,pairwise a ha b hb sameColor sameMask]
      · simp [sameColor]
  change ((_ && _ && _) = true)
  simpa only [Bool.and_eq_true,and_assoc] using And.intro present (And.intro pairs valid)

theorem all_good (limit : Nat) (rs : List (List Nat × Nat))
    (h : rs.all (quick limit) = true) : rs.all (good limit) = true :=
  List.all_eq_true.mpr fun r hr => quick_sound limit r (List.all_eq_true.mp h r hr)

end E19Packed.Fast
end

/- Source module EightColorTables -/
section
/- Exact rank-eight tables decoded from W9061633's sharp full-support archive.
Each triple lists the large-line masks, the packed colors in E19Packed.keys order,
and one point incident with exactly as many lines as there are colors. -/
namespace Erdos19.EightColor

abbrev Entry := List Nat × Nat × Nat

def checked (k : Nat) (t : Entry) : Bool :=
  E19Packed.Fast.quick k (t.1,t.2.1) && decide (E19Packed.keys t.1).Nodup &&
    (t.2.2 < 13) && ((E19Packed.keys t.1).countP (fun m => m.testBit t.2.2) == k)

def table10_0 : List Entry := [
  ([7,25,42,52,76,82,417,7680],0x32984067529843570660798345203675294857489467583011210693,6),
  ([7,25,42,52,76,82,897,7169],0x41359706809148563750617834926189365328484950239027072145,5),
  ([7,25,42,52,76,82,897,7170],0x13029846732798061480147639256427085174664385231059702153,5),
  ([7,25,42,52,76,82,897,7200],0x30894756257986230424375609867094852986346702530911218437,6),
  ([7,25,42,52,76,82,897,7296],0x81697240514785092658270916406943795670384167531032452138,5),
  ([7,25,42,52,76,82,898,7170],0x28314076931076924802143698781549669403595862403257257810,0),
  ([7,25,42,52,76,82,898,7172],0x21387045913054972804519328773854628607561782403269495610,0),
  ([7,25,42,52,76,82,898,7296],0x37468521941679253883195642705271620486551637483209793410,0)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table10_0_checked : table10_0.all (checked 10) = true := by decide +kernel

def models10 := table10_0

theorem all10 : models10.all (checked 10)=true := by
  exact table10_0_checked

def table11_0 : List Entry := [
  ([7,25,42,52,193,769,3084,5138],0x4278a596363a98270a428979735084062a8951674343210615157a42,6),
  ([7,25,42,52,193,769,3105,5132],0x6874a915221395807592874170694a06845a279a864321083a352109,6),
  ([7,25,42,52,193,770,3090,5132],0x5187a0963a16987343508a72798560367a02914a894321024245536a,6),
  ([7,25,42,52,193,770,3090,5153],0x6192a78544189a037a0789207925864658a721a3964321043535071a,6),
  ([7,25,42,52,193,800,3084,5138],0x4218a60373a19586202381a67459a1069457397a424321005785a368,6),
  ([7,25,42,52,193,800,3105,5132],0x357a64184739856a6248a7170a259061439a296a843210691855374,6),
  ([7,25,42,52,193,832,3084,5138],0x164a90738309a57869581307a0581461a8739432108460722425691a,7),
  ([7,25,42,52,193,832,3105,5132],0x298a76410519370480281647128a36605a7934321020986a5a459712,7),
  ([7,25,42,52,193,1792,2124,4178],0x7190a8364052934a18a76954276284a1064a517984321019283505a3,7),
  ([7,25,42,52,193,1792,2124,6162],0x541a67398a83957831746907a3065196405978a43210297620258a13,7),
  ([7,25,42,52,193,1792,2124,6177],0x957a410866a19458172453a72983614685a93424321069a737050869,7),
  ([7,25,42,52,193,1792,2316,4370],0x2653a9780340917a6a829145727a69381967368471432108450503a2,6)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_0_checked : table11_0.all (checked 11) = true := by decide +kernel

def table11_1 : List Entry := [
  ([7,25,42,52,193,1792,2316,6162],0x5296a7034034926381269a787a15069265013071a9432108874563a2,6),
  ([7,25,42,52,193,1792,2316,6177],0x4586a703203896a38a26957a764908276059390124432101141583a6,6),
  ([7,25,42,52,193,1792,2337,4364],0x3164a98525279680408793a269785031a260331a6843210771452649,6),
  ([7,25,42,52,193,1792,2337,6156],0x4591a72633679146857902a27093a8406a5479843a43210582156109,6),
  ([7,25,42,52,448,1600,2124,4178],0x6105a74930a192538384256a7478613259a807254321031687961094,7),
  ([7,25,42,52,448,1600,2124,6162],0x941a530622a39054815a7060792685127859a54321070a488136a493,7),
  ([7,25,42,52,448,1600,2188,4242],0x502a8196776903124842561a97548109a54321098a9547163a367025,8),
  ([7,25,42,52,448,1600,2188,6162],0x61a439875a8914683174092723a0649543210a978027984705568213,8),
  ([7,25,42,52,448,588,3584,4178],0x5361a74894986713a278295a64187a3940a29355432104a300561867,7),
  ([7,25,42,52,448,3584,4172,4242],0x369a019a46108578314a9075703a581645432101479709288526926a,8),
  ([7,25,42,52,448,3584,4172,4626],0x870a9149507162358142036917269543a2987543210a098234a6175a,7),
  ([7,25,42,52,76,82,385,7680],0x3a2685790597a2601328671a35907396182a8194a754321001846a95374,7)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_1_checked : table11_1.all (checked 11) = true := by decide +kernel

def table11_2 : List Entry := [
  ([7,25,42,52,76,82,385,7681],0x8a63547129178a635836914747a5268970193a5432102810640a872,7),
  ([7,25,42,52,76,82,385,7682],0x7a128450594017a8082743911735098493a8425432108a966706153,7),
  ([7,25,42,52,76,82,385,7712],0x9a317465a9876351582a3749876459a313240754321074a069a5102,7),
  ([7,25,42,52,76,82,385,7808],0xa6078439908642a3842a63757a6859425432108a490591716275108,8),
  ([7,25,42,52,76,82,386,7680],0x7a1046395096814a734871530a937496081a2a985154321038626092574,7),
  ([7,25,42,52,76,82,386,7681],0x5a297183197320582817a94587a295019047a354321084166036a82,7),
  ([7,25,42,52,76,82,386,7682],0x8a70243149617083082617493712890497a15254321038a564a9857,7),
  ([7,25,42,52,76,82,386,7684],0x2a801493a90148323892a10407a8631945897154321037656269a58,7),
  ([7,25,42,52,76,82,386,7808],0xa7805634960178a58175604378540396543210097a513a22624a187,8),
  ([7,25,42,52,76,82,896,7169],0x38a9721605691380729085267130418a62213a549654321083647740958,7),
  ([7,25,42,52,76,82,896,7170],0x58a1279642697408a1a089654174891063391a425654321008a37a53769,7),
  ([7,25,42,52,76,82,896,7296],0x5a478630969730a1581836904a7923408a6543210a8659431542728a916,8)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_2_checked : table11_2.all (checked 11) = true := by decide +kernel

def table11_3 : List Entry := [
  ([7,25,42,52,76,82,896,7201],0x56a32149839516040284395a239416a14a09586543210a977076253,7),
  ([7,25,42,52,76,82,896,7297],0xa7132984917208aa834710928196356543210809a149a36704a687,8),
  ([7,25,42,52,76,82,896,7298],0x3a9825471983647a483a7265205a89665432104231a971407a01683,8),
  ([7,25,42,52,76,146,1792,6241],0x541a098603a975618164a7237051628a68327045542109a2934a089,7),
  ([7,25,42,52,76,146,353,7680],0x3a409578279214385a48a751923273814a956a851542108769362a74,7),
  ([7,25,42,52,76,385,1537,6226],0x92a68373a092784a8792146172846038394575432100a11569a502,7),
  ([7,25,42,52,76,385,1537,6241],0x317a9042a409163518406729976208a323a58454321071885695a47,7),
  ([7,25,42,52,76,385,1538,6226],0x957a308102398a755826a14797a184600248a154321098a63630792,7),
  ([7,25,42,52,76,385,1568,6226],0x483a25072649a37808a7659127091a5481579a543210735136468a2,7),
  ([7,25,42,52,76,385,1568,6241],0x749a163828a94173381046591729056348750254321069a0a6a2784,7),
  ([7,25,42,52,76,385,1600,6226],0x47a28933209814718627a45873156a0459a2354321012a69637948,7),
  ([7,25,42,52,76,385,1600,6241],0x52a679121597068a819537487a2304919047354321089a366a5612,7)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_3_checked : table11_3.all (checked 11) = true := by decide +kernel

def table11_4 : List Entry := [
  ([7,25,42,52,76,385,1664,6226],0x6a1937834908a6186257419735912805432104375891a72a60a643,8),
  ([7,25,42,52,76,385,1664,6241],0x14a29758a6948102826739547912a835543210a758311463066a907,8),
  ([7,25,42,52,76,385,3584,4178],0x4702a1563092a1873518420935a5738249a1a9438754321079086605674,7),
  ([7,25,42,52,76,385,3584,4193],0x463a19751973a5684a809673155710834a9472809543210934826a5602,7),
  ([7,25,42,52,76,385,3584,4306],0x314a0685958a0741289075324a7312905a8543210817371266a6543,8),
  ([7,25,42,52,76,385,3584,4690],0x158a07297962850340831764922791589a14355432107154a6a6807,7),
  ([7,25,42,52,76,385,3584,4705],0x217a6095390a475819835042a757934121a804543210172866a7653,7),
  ([7,25,42,52,76,210,385,7680],0xa7081569293a6280758073965a179105386a5432105a22894649a103,8),
  ([7,25,42,52,76,385,594,7169],0x21a8365791092a586765801972337508972849a5432109a844630615,7),
  ([7,25,42,52,76,385,594,7170],0x39a8061744a9038561678a543092798a031504854321072821692a73,7),
  ([7,25,42,52,76,385,594,7172],0x41a92573823975184a9582a0317a73501482097543210139686a7645,7),
  ([7,25,42,52,76,385,594,7200],0x63a2809454a960725805897a62417958272490854321080a1a645617,7)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_4_checked : table11_4.all (checked 11) = true := by decide +kernel

def table11_5 : List Entry := [
  ([7,25,42,52,76,385,594,7232],0x97a05836463952a47040826793a27a301a9148554321037818667192,7),
  ([7,25,42,52,76,385,594,7296],0x1a732486069a7034282836a079473059a5432100a892729154665873,8),
  ([7,25,42,52,76,385,594,7680],0xa891476349137082a9807634a117693028a753543210a7254660159,7),
  ([7,25,42,52,76,385,609,7169],0x98a4361026391a0548548319a2627a3849710a55432108a770675943,7),
  ([7,25,42,52,76,385,609,7170],0x94a35207840987a325378294a5027856aa3518954321097611640873,7),
  ([7,25,42,52,76,385,609,7172],0x43a90781202961a3473482907a1a71692075189543210478586a2593,7),
  ([7,25,42,52,76,385,609,7200],0x57a926384a397502482a867493507498642985154321082a136a6517,7),
  ([7,25,42,52,76,385,609,7232],0x81a7936422795618a4148356a29374596298a055432107910a642803,7),
  ([7,25,42,52,76,385,609,7296],0x8a61495736908534171837609547504325432101078a384929672618,8),
  ([7,25,42,52,76,385,609,7680],0xa17598438946a301548a067539574036317a925432100782866251a,7),
  ([7,25,42,52,76,388,1537,6226],0x463a57917a49132658021a36174305829a280754321062889617945,7),
  ([7,25,42,52,76,388,1537,6241],0x415a083912a953080865972a8709a546927134543210842736a1065,7)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_5_checked : table11_5.all (checked 11) = true := by decide +kernel

def table11_6 : List Entry := [
  ([7,25,42,52,76,388,1540,6226],0x149a7502407926a5a8356027876a2351235104543210098896419a3,7),
  ([7,25,42,52,76,388,1544,6226],0x67a58136039875198271a358713295aa1502454321097644630a98,7),
  ([7,25,42,52,76,388,1600,6226],0x720a1586a6192703985634025780439a7a283454321008941697615,7),
  ([7,25,42,52,76,388,1664,6226],0x61a50847789a513480259a41746905a254321019047883a23671369,8),
  ([7,25,42,52,76,388,3584,4178],0x6251a8407594327a81a871639543726184a9024978543210a35906170a2,7),
  ([7,25,42,52,76,388,3584,4306],0x216a8435986145a078496075a2724a8905154321050a03973612364,8),
  ([7,25,42,52,76,388,3584,4690],0x458a76321926580a778609a42147912632a09554321089a03671348,7),
  ([7,25,42,52,76,210,388,7680],0xa4276895393a584726856947a327243598a1543210a17198060326a4,8),
  ([7,25,42,52,76,388,594,7169],0x40a2178566890214a5a48162570273015759a315432109a838630764,7),
  ([7,25,42,52,76,388,594,7170],0x47a180592509a284711284053a787693a35a19454321078362601a65,7),
  ([7,25,42,52,76,388,594,7172],0x23a684705059826a733a825064717685470249854321019a1a607312,7),
  ([7,25,42,52,76,388,594,7176],0x47a3265913a9671854138a972459758a641850254321087a02610693,7)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_6_checked : table11_6.all (checked 11) = true := by decide +kernel

def table11_7 : List Entry := [
  ([7,25,42,52,76,388,594,7232],0x12a0657380391568a251890a26387349697405a5432106754263a814,7),
  ([7,25,42,52,76,388,594,7296],0xa9671258197a5680298102a567728536543210a908312354460179a,8),
  ([7,25,42,52,76,388,594,7680],0x3a728014579432580a280a439575708421809a4543210689696a5763,7),
  ([7,25,42,52,76,448,1600,6226],0x914a270664193a872871054aa7086925935708543210a4153616893,7),
  ([7,25,42,52,76,448,1664,6226],0x63a82519589410a68309274a7490a652543210a2759385771693618,8),
  ([7,25,42,52,76,448,3584,4178],0x1427a893689362574a28a19756317936a8549304a55432104270061a289,7),
  ([7,25,42,52,76,448,3584,4690],0x415a369709786a135a84057369971486218473543210a840265792a,7),
  ([7,25,42,52,76,448,594,7169],0x91a062538459236a802085a1643871063239a745432108197a670485,7),
  ([7,25,42,52,76,448,594,7170],0x65a147289149386a724387951a687395a2109a7543210a5102640783,7),
  ([7,25,42,52,76,448,594,7172],0x84a135679639842a5135896a14217a49509872a54321074800651973,7),
  ([7,25,42,52,76,448,594,7232],0x17a3659422394875a65182763944760a8a29805543210719036408a7,7),
  ([7,25,42,52,76,448,594,7296],0x3a560972459407a8639832a540774106a543210758a39a2818613465,8)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_7_checked : table11_7.all (checked 11) = true := by decide +kernel

def table11_8 : List Entry := [
  ([7,25,42,52,76,448,594,7680],0x4a08725931954078a2a8375902407a591298735543210179686430a6,7),
  ([7,25,42,52,76,896,3200,4178],0x694a105371947208a3a8013267453680926543210320a4689a68571a495,8),
  ([7,25,42,52,76,896,3200,4306],0x861a4072a930275610827159a392846356543210620987a547a3964,8),
  ([7,25,42,52,76,896,3200,4434],0x32a671989a2084761867190a4365432109512182903aa9605783275,9),
  ([7,25,42,52,76,210,896,7169],0x8a319074609647158338971560452946a1654321041a583627293087,8),
  ([7,25,42,52,76,210,896,7170],0x8a4103762196437208a8391267439504266543210a8152a757058413,8),
  ([7,25,42,52,76,210,896,7172],0x5a924370829548a073983a751241a0483665432102a413796785162a,8),
  ([7,25,42,52,76,210,896,7232],0x9a543170659408a637a8139056432068416543210690895a27a41829,8),
  ([7,25,42,52,76,210,896,7296],0x3a21856796952103a758379106aa02849165432106a929434707a465,8),
  ([7,25,42,52,76,210,896,7424],0xa897364529a70586248456920a765432104960a852956a81170184a9,9),
  ([7,25,42,52,76,896,1106,6177],0x583a19602025946183628a493305a1499610a8465432102a77753926,7),
  ([7,25,42,52,76,896,1106,6209],0x716a394080349172a6498a51608a6592120a85365432104952796084,7)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_8_checked : table11_8.all (checked 11) = true := by decide +kernel

def table11_9 : List Entry := [
  ([7,25,42,52,76,896,1106,6273],0x34a9217501395470a22849506065189a65432102a06937318a743827,8),
  ([7,25,42,52,76,896,1106,6274],0x4a3798514190a378528391a783a50966543210140a692a825741023,8),
  ([7,25,42,52,76,896,1106,6276],0x69a74850358932a6741843a97563204a6543210a0593218912747815,8),
  ([7,25,42,52,76,896,1106,6336],0x53a071926309a14765a8427692896451654321065013a13780753928,8),
  ([7,25,42,52,76,896,1106,7169],0x58a1926706a940715802817932198a49605431654321087a357a3486,7),
  ([7,25,42,52,76,896,1106,7172],0x15a4829062a9105468048312a6854392906381654321073a79701275,7),
  ([7,25,42,52,76,896,1106,7296],0x5a192486349238615a68715282a903165432105a12986478097a6054,8),
  ([7,25,42,52,76,896,3090,5153],0x4687a0392302985a704a89371a4852621753a5346081431056927084,6),
  ([7,25,42,52,76,97,146,7936],0xa32768519732861a82145a737a984325647a1982542101903805a94,7),
  ([7,25,42,76,97,146,1792,6196],0x512a38642639a148869a301778509a236981750a542102774314a69,7),
  ([7,25,42,76,97,146,308,7680],0x5a719382629a68175378154a3923728a65146894154210600039475a,7),
  ([7,25,42,76,146,1792,2145,4148],0x7905a43185129a48681a26074789452a66a108749542107263339015,7)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_9_checked : table11_9.all (checked 11) = true := by decide +kernel

def table11_10 : List Entry := [
  ([7,25,42,76,176,1792,2130,4193],0x4683a5012102935868720439a7263a94164189a0753210079a546825,7),
  ([7,25,42,76,385,1537,2100,4178],0x6932a7584317904a8a846210707284a969183455432103a015566973,7),
  ([7,25,42,76,385,1537,2100,4193],0x6213a57940259341a1869a3479743068a7a40285432109260756a513,7),
  ([7,25,42,76,385,1538,2100,4178],0x1064a379558092a43283964a757a2934071a83954321064887160512,7),
  ([7,25,42,76,385,1538,2130,4193],0x4925a807658a9036208a72631371659a0924781543210950374648a9,7),
  ([7,25,42,76,385,1544,2100,4178],0x7240a1583124938a53845a6798719536a7a29515432102089006a342,7),
  ([7,25,42,76,385,1544,2100,4193],0x2465a780365497a13a80213578731a2401703925432106899896465a,7),
  ([7,25,42,76,385,1552,2100,4178],0x8714a90650a196437589162a30736589282a39754321070a2546a894,7),
  ([7,25,42,76,385,1552,2145,4148],0x3462a71507589260498a205634709832a3507a154321068981164357,7),
  ([7,25,42,76,385,1568,2100,4193],0x4562a1897085913a7182967343702954148a70954321076836a6a102,7),
  ([7,25,42,76,385,1568,2130,4148],0x1548a732032597a0448a60279079a86352a79315432100389816451a,7),
  ([7,25,42,76,385,1568,2130,4193],0x2751a4096037984659865341a07196a84258a345432106703a268972,7)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_10_checked : table11_10.all (checked 11) = true := by decide +kernel

def table11_11 : List Entry := [
  ([7,25,42,76,385,1664,2100,4178],0x713a025480894a31283697a24741269a054321013a98797a65560813,8),
  ([7,25,42,76,385,1664,2100,4193],0x625a04879139420758675304a78201a64543210732a589a118964572,8),
  ([7,25,42,76,180,385,3584,4178],0x652a390419a471825381a67394274185a3695432102973058060614a,8),
  ([7,25,42,76,180,385,3584,4193],0x801a95643951307a6287961a5237309652a8543210a0428774683149,8),
  ([7,25,42,76,385,564,3584,4178],0x7931a5680093825a6478630452aa70895295348543210a1741667193,7),
  ([7,25,42,76,385,564,3584,4193],0x5627a049849206a8712801a7459a780649815035432107a433566982,7),
  ([7,25,42,76,385,609,3584,4148],0x6594a032839105a8720831692a72785068597a154321029474a64803,7),
  ([7,25,42,76,392,1544,2100,4178],0x5237a186461a9472338a5794157264a9890148254321076a08061357,7),
  ([7,25,42,76,392,1552,2100,4178],0x1435a098604397a68a861237587a2560109174254321083a25961349,7),
  ([7,25,42,76,392,1552,2145,4148],0x6759a1842a14923751826093507632a893a5827543210907084649a6,7),
  ([7,25,42,76,392,1664,2100,4178],0x792a08163039425a68637452a7a65809454321082a93771941163028,8),
  ([7,25,42,76,180,392,3584,4178],0x690a4231597a10843281706432a78162a943543210209348856a0516,8)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_11_checked : table11_11.all (checked 11) = true := by decide +kernel

def table11_12 : List Entry := [
  ([7,25,42,76,392,564,3584,4178],0x3642a0518894570a62583a24709a72985094371543210163916682a4,7),
  ([7,25,42,76,400,1552,2100,4178],0x1580a79624a89325698236a07376905247254a1543210a85401618a3,7),
  ([7,25,42,76,400,1552,2145,4148],0x1567a04933049a865186a79028731952a2503a954321098787461654,7),
  ([7,25,42,76,400,1568,2130,4148],0x6930a7854143950a22805764317295806a7459854321031918a692a7,7),
  ([7,25,42,76,400,1568,2130,4193],0x3485a79626429510a980351a717906a353a870454321098518264729,7),
  ([7,25,42,76,400,1664,2100,4178],0x812a53974049237518652a9477a81056954321079108a1260a364253,8),
  ([7,25,42,76,400,1664,2145,4148],0x43a718656493815787029a317280a19654321081402934a9a566578,8),
  ([7,25,42,76,225,400,3584,4148],0x102a7954690624a783842139a677943160a8543210832079856a1025,8),
  ([7,25,42,76,400,564,3584,4178],0x5692a01384967281a3983214a7557a6248a0731543210179408695a6,7),
  ([7,25,42,76,400,564,3584,4193],0x1237a0465493275a6858634179a2746a1a8910354321012390560724,7),
  ([7,25,42,76,400,609,3584,4148],0x8602a719409671245a78410a5295796a88941a3543210a3433269057,7),
  ([7,25,42,76,180,896,3200,4178],0x816a2305729a175406085962a7434a91856543210145972893708613,8)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_12_checked : table11_12.all (checked 11) = true := by decide +kernel

def table11_13 : List Entry := [
  ([7,25,42,76,308,896,3200,4178],0x75a1096349021a84568a472906165432109435541a829a388376107a,9),
  ([7,25,42,193,769,1356,3073,4116],0x301925a48761a09258791856837a045364050974479310164a26283,5),
  ([7,25,42,193,769,1362,3073,4164],0x17239a864558a7943201385483790a6061752467483105906a41273,5),
  ([7,25,42,193,769,1426,3073,4164],0x65179a403242839510a328642076a5856435374179310a98709a286,5),
  ([7,25,42,193,769,1420,3073,4416],0x37512a4960627a4980523684418703a0639525472937a1081a96128,4),
  ([7,25,42,193,769,1428,3073,4416],0x6428a539170a42971833189019746a56595074685a31084052832a6,5),
  ([7,25,42,193,769,1684,3073,4416],0x3792a815462746910a82384a87a186a39556949527310680504a273,5),
  ([7,25,42,193,770,1356,3073,4353],0x712908a35642361908a04783139756a706a56025413261045a88429,4),
  ([7,25,42,193,770,1364,3073,4353],0x5643a2189a3789465116803307842926a5a9084763107372951254,5),
  ([7,25,42,193,770,3073,4353,5202],0x82360a4a105679210a92806a98757928568495673403121543324a0,2),
  ([7,25,42,193,770,3073,4353,5204],0x432a8901679a38553a87112794a6456209509734a03107567288214,5),
  ([7,25,42,52,97,385,1537,6145],0x7493a2086131269a40785180264a0273a5866184a3589a0432107359745912,6)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_13_checked : table11_13.all (checked 11) = true := by decide +kernel

def table11_14 : List Entry := [
  ([7,25,42,84,97,385,1537,6145],0x249a15607360a923574148391507278193560871355432109406888a67aa49,7),
  ([7,25,42,97,140,385,1537,6145],0x397621a045a1235796049216845758647a328061a30a51437a321080499826,4),
  ([7,25,42,97,148,385,1537,6145],0x9274a0563176309214a512854a065a7801946a20485137321067a583984972,6),
  ([7,25,42,97,385,642,1537,6145],0x1498567a35016374a987126398a958a37a280650a78596470321124231450,2),
  ([7,25,42,97,385,644,1537,6145],0x927160a358238715906a53a78401a08795346192825a945273a10846409623,4),
  ([7,25,42,97,385,1537,2688,6145],0x75268940a34305869a5130a2860613a781a9864a8035979456321112972750,2),
  ([7,25,42,97,180,385,1537,6145],0x2439a076585624978a03708314961372098565a04957a3210431a864152,6),
  ([7,25,42,97,212,385,1537,6145],0x43a51279060691a543728369a751790a15845432100a74363968262780a,8),
  ([7,25,42,97,385,652,1537,6145],0x735802a96165a37891029a3085242a679146378215646853a1041409723,4),
  ([7,25,42,97,385,660,1537,6145],0x3416a85927a231957684948027655738a6240a85a3932109764010741a3,6),
  ([7,25,42,97,385,1537,2690,6145],0x50912487a6217a6093067198449153705786a369a5a5410323138a28240,2),
  ([7,25,42,97,385,1537,2692,6145],0x69487a132307498156128a4785173a2a64733857949a63910052910528,4)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_14_checked : table11_14.all (checked 11) = true := by decide +kernel

def table11_15 : List Entry := [
  ([7,25,42,97,385,692,1537,6145],0x7640a215931502976a3459802346374269a82757a3210968a814105,6),
  ([7,25,42,97,385,724,1537,6145],0x54a3801769759168a043840396a276a8543210a9534756821269147,8),
  ([7,25,42,97,385,1537,2700,6145],0x985376a0213127962160847a30472a867048257439535104a591923,4),
  ([7,25,42,97,385,1537,2708,6145],0x3124a856091a904676894a52976356305485a07321072a778014193,6),
  ([7,25,97,170,212,385,1537,6145],0x61a9304825a493215086851274397298a56354321068652a70607a14,8),
  ([7,25,97,170,340,385,1537,6145],0xa641853977945860a311243956a76543210583a7806a08728029745,9),
  ([7,25,97,170,385,564,1537,6145],0x9256a078414517968a023185672a8974667209454832109630aa3417,6),
  ([7,25,97,170,385,596,1537,6145],0x3a28695713a9715602881a257647518654321008a63087349469715,8),
  ([7,25,97,170,385,1537,2572,6145],0x581634a90212a0598726a8493512976a06849958457132107303782a,4),
  ([7,25,97,170,385,1537,2580,6145],0x5174a620936a3927121809a7482794a61453957a3210a55680308412,6),
  ([7,25,97,172,210,385,3584,4106],0x315a8467029278a065185a2037697039612a8543210695789461a043,8),
  ([7,25,97,172,340,385,3584,4106],0x3a96845121536a24870a271456887654321025a1090430279478a63,9)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_15_checked : table11_15.all (checked 11) = true := by decide +kernel

def table11_16 : List Entry := [
  ([7,25,97,170,212,385,3584,4610],0x51a40267899218063a789a5236707a861502543210469a49346713a5,8),
  ([7,25,97,170,338,385,3584,4610],0x60923157a85024a897334a279856036a857282689504032141a16540,2),
  ([7,25,97,172,340,385,3584,4610],0xa21368947a57318624876543210468a02317162a9a028345935096a,10),
  ([7,25,42,52,76,97,896,7168],0x63a0289175259173860a928361a05743508a1a10649865432107264795a423,7),
  ([7,25,42,52,97,204,896,7168],0x4a21389605a913605824980412653a08321566543210958397a77a27419,8),
  ([7,25,42,52,97,896,1228,7168],0x5a041963871948a60573687154320849a6543210652870a2a798426,8),
  ([7,25,42,97,180,332,896,7168],0xa8491756029458607a21816402a97565432102963218913537037964,9),
  ([7,25,42,97,180,896,1100,7168],0x6a3842190549231058a6381a96220a85916543210498a17370769274,8),
  ([7,25,97,170,212,896,1153,7168],0xa27635198396201a8571832a067a482965654321094970449758163,8),
  ([7,25,97,170,896,1076,1153,7168],0x682a354790507926843a25897701a38967239a159832104613a41472,6),
  ([7,25,44,98,385,1537,2698,6145],0x410278a395180492a796803232978526479805646a33a106a511524,4),
  ([7,25,44,98,385,1537,2706,6145],0x4596a321805092a41086a37237a626745a858433210516771924985,6)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_16_checked : table11_16.all (checked 11) = true := by decide +kernel

def table11_17 : List Entry := [
  ([7,25,44,98,385,1537,2708,6145],0x5023a61498a195807689403237a5668590a51a73210029172144765,6),
  ([7,25,98,138,385,1537,2708,6145],0x46381a27093279865a987062a573006149835a68232105554171493,5),
  ([7,25,98,138,385,1537,2834,6145],0x49018735a27825092601a9854506738469a057a4192342161373680,2),
  ([7,25,98,138,385,1537,2836,6145],0x41307a2598023941a72861358673a069795a41a8532109065916472,5),
  ([7,25,98,140,385,1537,2706,6145],0x1578a9362a23917427856310a7489617a8152506321040469394a5,5),
  ([7,25,98,140,385,1537,2834,6145],0x96532a187026197040786a53a5739a612952106383210a948174456,5),
  ([7,25,98,140,385,1537,2836,6145],0x32079a654142a90716782a05a3718268a1580068532109385939476,5),
  ([7,25,98,168,385,1537,2706,6145],0x70826153a9175a692a963084319a705496a35a84203821548514770,2),
  ([7,25,98,168,385,1537,2708,6145],0x1392a6480741976a27895a300721563a57851321015864958640472,6),
  ([7,25,98,168,385,1537,2834,6145],0x52390148a62638099367048101467a0768157754263521375a4a990,2),
  ([7,25,98,168,385,1537,2836,6145],0x7148a053920a951393816a4547a566270502732107381086821644a,6),
  ([7,25,98,385,648,1537,2834,6145],0x23470518a9315a095017698492779a63845aa248043121568a62670,2)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_17_checked : table11_17.all (checked 11) = true := by decide +kernel

def table11_18 : List Entry := [
  ([7,25,98,385,648,1537,2836,6145],0x93247a0685720956a31824502788601a560793653210aa914619473,5),
  ([7,25,98,385,648,1537,3346,6145],0x45063789a118704910678a6847319369a354a845153421a25927260,2),
  ([7,25,98,385,648,1537,3348,6145],0x93408a765264298336841907a4836a5a5269159732106301021849a,5),
  ([7,25,98,385,650,788,1537,6145],0x58472a9306045639782a1a7849320786709508165a32108416a13457,5),
  ([7,25,98,385,650,1298,1537,6145],0x38479160a27a02681493409a8952071a3630a5824a45362151568770,2),
  ([7,25,98,385,652,1300,1537,6145],0x51349a08620458391a26268318a7250649759381523210a77970a458,5),
  ([7,25,98,385,1537,2696,3344,6145],0x31976048a2819a9a4581458a733a2651235607425637281457068990,2),
  ([7,25,98,385,650,788,1537,6152],0x2438a9715548239107a2798a14617a69305867526321003635a1449,5),
  ([7,25,98,385,650,1292,1537,6152],0x410836a92525840196a331789a9473726329504a8630a81070561527,4),
  ([7,25,98,385,652,786,1537,6152],0x48916a73257218396a54a9281503a75682052a8971321056060434a8,5),
  ([7,25,98,385,652,1300,1537,6152],0x32547a906874023985a6958a2897a51693057868a23210171146a459,5),
  ([7,25,98,385,545,1538,2220,6145],0x104752a396653294043987a5831794a7652995a46703101802a1823,4)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_18_checked : table11_18.all (checked 11) = true := by decide +kernel

def table11_19 : List Entry := [
  ([7,25,98,385,1538,2186,2324,6145],0x2831a975616299a7846234037198a563095740a683210204a852459,5),
  ([7,25,98,385,1538,2186,4370,6145],0x198207a28175097a563089a032157604361745694a9a312145642880,2),
  ([7,25,98,385,1538,2188,4372,6145],0x2476a905a78926960817a409278165a6311508953732107a15432469,5)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table11_19_checked : table11_19.all (checked 11) = true := by decide +kernel

def models11 := table11_0 ++ table11_1 ++ table11_2 ++ table11_3 ++ table11_4 ++ table11_5 ++ table11_6 ++ table11_7 ++ table11_8 ++ table11_9 ++ table11_10 ++ table11_11 ++ table11_12 ++ table11_13 ++ table11_14 ++ table11_15 ++ table11_16 ++ table11_17 ++ table11_18 ++ table11_19

theorem all11 : models11.all (checked 11)=true := by
  simp only [models11,List.all_append,table11_0_checked,table11_1_checked,table11_2_checked,table11_3_checked,table11_4_checked,table11_5_checked,table11_6_checked,table11_7_checked,table11_8_checked,table11_9_checked,table11_10_checked,table11_11_checked,table11_12_checked,table11_13_checked,table11_14_checked,table11_15_checked,table11_16_checked,table11_17_checked,table11_18_checked,table11_19_checked,Bool.and_self]

theorem exact_table_counts : models10.length=8 ∧ models11.length=231 := by decide +kernel

theorem data_for_each {k : Nat} {t : Entry} (accepted : checked k t=true) :
    E19Packed.good k (t.1,t.2.1)=true ∧ (E19Packed.keys t.1).Nodup ∧ t.2.2<13 ∧
      (E19Packed.keys t.1).countP (fun m => m.testBit t.2.2)=k := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at accepted
  exact ⟨E19Packed.Fast.quick_sound _ _ accepted.1.1.1,
    accepted.1.1.2,accepted.1.2,accepted.2⟩

end Erdos19.EightColor
end

/- Source module EightExactColors -/
section
namespace Erdos19.EightColor

abbrev Lines (masks : List Nat) := ↥(E19Packed.keys masks).toFinset

/-- Two different intersecting lines receive different colors. -/
def Proper (masks : List Nat) (k : Nat) (c : Lines masks → Fin k) : Prop :=
  ∀ x y, x ≠ y → c x=c y → (x.val &&& y.val)=0

private theorem unpack_first (keys : List Nat) (code : Nat) :
    (E19Packed.unpack keys code).map Prod.fst=keys := by
  induction keys generalizing code with
  | nil => rfl
  | cons a tail ih => simp [E19Packed.unpack,ih]

theorem coloring_from_checked_rows {k : Nat} {t : Entry} (accepted : checked k t=true) :
    ∃ c : Lines t.1 → Fin k, Proper t.1 k c := by
  classical
  let rows := E19Packed.unpack (E19Packed.keys t.1) t.2.1
  have official := (data_for_each accepted).1
  have tests : rows.all (fun a => decide (a.2 < k) && rows.all (fun b =>
      a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0))=true :=
    (Bool.and_eq_true_iff.mp official).2
  have coverage (x : Lines t.1) : ∃ r ∈ rows, r.1=x.val := by
    have found : x.val ∈ rows.map Prod.fst := by
      rw [show rows.map Prod.fst=E19Packed.keys t.1 from unpack_first _ _]
      exact List.mem_toFinset.mp x.property
    exact List.mem_map.mp found
  choose row member repr using coverage
  have rowTest (x : Lines t.1) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tests (row x) (member x))
  let color : Lines t.1 → Fin k := fun x => ⟨(row x).2,of_decide_eq_true (rowTest x).1⟩
  refine ⟨color,?_⟩
  intro x y diff same
  have unequal : (row x).1 ≠ (row y).1 := fun q => diff (Subtype.ext (by simpa only [repr] using q))
  have equal : (row x).2=(row y).2 := congrArg Fin.val same
  have test := List.all_eq_true.mp (rowTest x).2 (row y) (member y)
  have mask : (row x).1 &&& (row y).1=0 := by simpa [unequal,equal] using test
  simpa only [repr] using mask

theorem no_color_below_star {k : Nat} {t : Entry} (accepted : checked k t=true)
    {c : Nat} (paint : Lines t.1 → Fin c) (legal : Proper t.1 c paint) : k ≤ c := by
  classical
  let keys := E19Packed.keys t.1
  let p := t.2.2
  let star := (keys.filter (fun m => m.testBit p)).toFinset
  have fact := data_for_each accepted
  have size : star.card=k := by
    change (keys.filter (fun m => m.testBit p)).toFinset.card=k
    rw [List.toFinset_card_of_nodup (fact.2.1.filter _),←List.countP_eq_length_filter]
    exact fact.2.2.2
  have inStar (x : ↥star) : x.val∈keys ∧ x.val.testBit p=true :=
    List.mem_filter.mp (List.mem_toFinset.mp x.property)
  let embed : ↥star → Lines t.1 := fun x => ⟨x.val,List.mem_toFinset.mpr (inStar x).1⟩
  have inject : Function.Injective (fun x : ↥star => paint (embed x)) := by
    intro x y same
    by_contra diff
    have ne : embed x ≠ embed y := fun h => diff (Subtype.ext (by simpa only [embed] using congrArg Subtype.val h))
    have zero := legal (embed x) (embed y) ne same
    change (x.val &&& y.val)=0 at zero
    have bits := congrArg (fun m : Nat => m.testBit p) zero
    simp only [Nat.testBit_and,(inStar x).2,(inStar y).2,Nat.zero_testBit] at bits
  have bound := Fintype.card_le_of_injective (fun x : ↥star => paint (embed x)) inject
  simpa only [Fintype.card_coe,Fintype.card_fin,size] using bound

/-- Exact chromatic index for any of the 239 checked rank-eight completions. -/
theorem exact_index_of_table {k : Nat} {t : Entry} (accepted : checked k t=true) :
    (∃ paint : Lines t.1 → Fin k, Proper t.1 k paint) ∧
      ∀ j, (∃ paint : Lines t.1 → Fin j, Proper t.1 j paint) → k ≤ j := by
  refine ⟨coloring_from_checked_rows accepted,?_⟩
  rintro j ⟨paint,legal⟩
  exact no_color_below_star accepted paint legal

theorem rank_eight_exact_indices :
    (∀ t ∈ models10, (∃ paint : Lines t.1 → Fin 10, Proper t.1 10 paint) ∧
      ∀ j, (∃ paint : Lines t.1 → Fin j, Proper t.1 j paint) → 10 ≤ j) ∧
    (∀ t ∈ models11, (∃ paint : Lines t.1 → Fin 11, Proper t.1 11 paint) ∧
      ∀ j, (∃ paint : Lines t.1 → Fin j, Proper t.1 j paint) → 11 ≤ j) := by
  exact ⟨fun t ht => exact_index_of_table (List.all_eq_true.mp all10 t ht),
    fun t ht => exact_index_of_table (List.all_eq_true.mp all11 t ht)⟩

end Erdos19.EightColor
end

/- Source module EightClassifiedColor -/
section
namespace Erdos19.EightSearch
open EightColor E19Seven

private def coloredModels := (models10.map Prod.fst) ++ (models11.map Prod.fst)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem every_catalogue_model_colored :
    catalogue.toList.all coloredModels.contains=true := by decide +kernel

theorem catalogue_packed_entry {idx : Nat} {masks : List Nat}
    (present : catalogue[idx]?=some masks) :
    ∃ k code, k≤13 ∧ E19Packed.good k (masks,code)=true := by
  have member : masks∈catalogue.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? present)
  have found := List.contains_iff_mem.mp
    (List.all_eq_true.mp every_catalogue_model_colored masks member)
  obtain ten|eleven := List.mem_append.mp found
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ten
    exact ⟨10,t.2.1,by decide,(data_for_each (List.all_eq_true.mp all10 t ht)).1⟩
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp eleven
    exact ⟨11,t.2.1,by decide,(data_for_each (List.all_eq_true.mp all11 t ht)).1⟩

private theorem eight_rows_in_every_model :
    catalogue.toList.all (fun masks => masks.length==8)=true := by decide +kernel

theorem catalogue_model_length {idx : Nat} {masks : List Nat}
    (present : catalogue[idx]?=some masks) : masks.length=8 := by
  have member:=Array.mem_toList_iff.mpr (Array.mem_of_getElem? present)
  exact beq_iff_eq.mp (List.all_eq_true.mp eight_rows_in_every_model masks member)

/-- From the executable census index one obtains an actual optimal coloring
function on the representative, including every two-point completion line. -/
theorem optimal_representative {idx : Nat} {masks : List Nat}
    (present : catalogue[idx]? = some masks) :
    ∃ k : Nat,(k=10 ∨ k=11) ∧ (∃ paint : Lines masks → Fin k, Proper masks k paint) ∧
      ∀ j,(∃ paint : Lines masks → Fin j, Proper masks j paint) → k≤j := by
  have member : masks∈catalogue.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? present)
  have found := List.contains_iff_mem.mp
    (List.all_eq_true.mp every_catalogue_model_colored masks member)
  obtain ten|eleven := List.mem_append.mp found
  · obtain ⟨t,ht,htm⟩:=List.mem_map.mp ten
    subst masks
    exact ⟨10,Or.inl rfl,(rank_eight_exact_indices.1 t ht).1,(rank_eight_exact_indices.1 t ht).2⟩
  · obtain ⟨t,ht,htm⟩:=List.mem_map.mp eleven
    subst masks
    exact ⟨11,Or.inr rfl,(rank_eight_exact_indices.2 t ht).1,(rank_eight_exact_indices.2 t ht).2⟩

theorem registered_eight_optimal_representative (points : List Nat) (inc : Nat → Nat → Bool)
    (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<8 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (full : ∀ p∈points,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP (inc 6))+
      cost (points.countP (inc 7))≤23) :
    ∃ idx masks order k,catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm (points.map (eightMask inc)) ∧
      (k=10 ∨ k=11) ∧ (∃ paint : Lines masks → Fin k, Proper masks k paint) ∧
      ∀ j,(∃ paint : Lines masks → Fin j, Proper masks j paint) → k≤j := by
  obtain ⟨idx,masks,order,found,ranked,incidence⟩:=
    registered_eight_models points inc distinct thirteen meet linear sizes full budget
  obtain ⟨k,size,upper,lower⟩:=optimal_representative found
  exact ⟨idx,masks,order,k,found,ranked,incidence,size,upper,lower⟩

end Erdos19.EightSearch
end

/- Source module E19Incidence -/
section
/- A new line in a linear family meets each old line at most once.
Among old points with a fixed nonempty incidence signature, the new line
therefore selects at most one. Disjoint transpositions can send every such
selected point simultaneously to the chosen representative of its signature. -/
namespace E19Incidence

variable {V I : Type} (old : I → V → Prop) (selected : V → Prop)

def signature (x : V) : I → Prop := fun i => old i x

theorem unique_of_signature
    (linear : ∀ i x y, selected x → selected y → old i x → old i y → x = y)
    {x y : V} (hx : selected x) (hy : selected y)
    (same : signature old x = signature old y)
    (used : ∃ i, old i x) : x = y := by
  obtain ⟨i,hi⟩ := used
  apply linear i x y hx hy hi
  exact Eq.mp (congrFun same i) hi

private noncomputable def exchange (a b x : V) : V := by
  classical
  exact if x = a then b else if x = b then a else x

private theorem exchange_twice (a b x : V) : exchange a b (exchange a b x) = x := by
  classical
  by_cases ha : x = a
  · subst x
    by_cases ab : a = b
    · subst b; simp [exchange]
    · simp [exchange,Ne.symm ab]
  · by_cases hb : x = b
    · subst x; simp [exchange,ha]
    · simp [exchange,ha,hb]

private theorem exchange_source (a b : V) : exchange a b a = b := by
  classical
  simp [exchange]

private theorem exchange_signature {a b x : V}
    (ha : signature old a = signature old x)
    (hb : signature old b = signature old x) :
    signature old (exchange a b x) = signature old x := by
  classical
  by_cases ea : x = a
  · simpa [exchange,ea] using hb
  · by_cases eb : x = b
    · subst x
      simpa [exchange,ea] using ha
    · simp [exchange,ea,eb]

/-- The representative is prescribed only for incidence signatures that a new
line uses. Unused points, including the distinguished hole, remain fixed. -/
theorem normalize (rep : (I → Prop) → V)
    (rep_type : ∀ x : V, signature old (rep (signature old x)) = signature old x)
    (linear : ∀ i x y, selected x → selected y → old i x → old i y → x = y) :
    ∃ f : V → V,
      (∀ x, f (f x) = x) ∧
      (∀ i x, old i (f x) ↔ old i x) ∧
      (∀ x, selected x → (∃ i, old i x) → f x = rep (signature old x)) ∧
      (∀ x, (∀ i, ¬ old i x) → f x = x) := by
  classical
  let active (t : I → Prop) : Prop := ∃ x, selected x ∧ signature old x = t ∧ ∃ i, t i
  let swapAt (t : I → Prop) (x : V) : V :=
    if h : active t then exchange (Classical.choose h) (rep t) x else x
  let f (x : V) := swapAt (signature old x) x
  have invariant (x : V) : signature old (f x) = signature old x := by
    dsimp only [f,swapAt]
    split
    next h =>
      exact exchange_signature old (Classical.choose_spec h).2.1 (rep_type x)
    next => rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x
    change swapAt (signature old (f x)) (swapAt (signature old x) x) = x
    rw [invariant x]
    dsimp only [swapAt]
    split
    next => exact exchange_twice _ _ _
    next => rfl
  · intro i x
    exact Iff.of_eq (congrFun (invariant x) i)
  · intro x hx used
    have h : active (signature old x) := ⟨x,hx,rfl,used⟩
    have witness := Classical.choose_spec h
    have eq : Classical.choose h = x :=
      unique_of_signature old selected linear witness.1 hx witness.2.1
        (by obtain ⟨i,hi⟩ := used; exact ⟨i,Eq.mpr (congrFun witness.2.1 i) hi⟩)
    change swapAt (signature old x) x = _
    simp only [swapAt,dif_pos h,eq,exchange_source]
  · intro x empty
    have h : ¬ active (signature old x) := by
      rintro ⟨_,_,_,i,hi⟩
      exact empty i hi
    change swapAt (signature old x) x = _
    simp only [swapAt,dif_neg h]

/-- An ordered list of distinct fresh points can be sent to any equally long
ordered list of distinct fresh points. Every point outside the two lists is
fixed. Apply this to the consecutive new indices in a census augmentation. -/
theorem align_fresh (sources targets : List V) (left : sources.Nodup)
    (right : targets.Nodup) (size : sources.length = targets.length) :
    ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      sources.map f = targets ∧ (∀ x, x ∉ sources → x ∉ targets → f x = x) := by
  classical
  suffices main : ∀ n, ∀ s t : List V, s.length = n → t.length = n →
      s.Nodup → t.Nodup →
      ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
        s.map f = t ∧ (∀ x, x ∉ s → x ∉ t → f x = x) from
    main sources.length sources targets rfl size.symm left right
  intro n
  induction n with
  | zero =>
    intro s t hs ht _ _
    have es := List.length_eq_zero_iff.mp hs
    have et := List.length_eq_zero_iff.mp ht
    subst s; subst t
    exact ⟨id,id,fun _ => rfl,fun _ => rfl,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    intro s t hs ht ns nt
    cases s with
    | nil => simp at hs
    | cons a rest =>
     cases t with
     | nil => simp at ht
     | cons b tail =>
      let swap := exchange a b
      have invol (x : V) : swap (swap x) = x := exchange_twice _ _ _
      have inj {x y : V} (e : swap x = swap y) : x = y :=
        (invol x).symm.trans ((congrArg swap e).trans (invol y))
      have swapa : swap a = b := exchange_source a b
      have nodup (l : List V) (h : l.Nodup) : (l.map swap).Nodup := by
        induction l with
        | nil => exact List.nodup_nil
        | cons x z ind =>
          obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
          apply List.nodup_cons.mpr
          refine ⟨?_,ind nd⟩
          intro mem
          obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
          exact fresh (inj eq ▸ hy)
      have bfree : b ∉ rest.map swap := by
        intro mem
        obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
        exact (List.nodup_cons.mp ns).1 (inj (eq.trans swapa.symm) ▸ hy)
      obtain ⟨u,v,vu,uv,mapped,fixed⟩ := ih (rest.map swap) tail
        (by simpa using hs) (by simpa using ht) (nodup _ (List.nodup_cons.mp ns).2)
        (List.nodup_cons.mp nt).2
      refine ⟨fun x => u (swap x),fun x => swap (v x),?_,?_,?_,?_⟩
      · intro x; exact (congrArg swap (vu (swap x))).trans (invol x)
      · intro x; exact (congrArg u (invol (v x))).trans (uv x)
      · have ub : u b = b := fixed b bfree (List.nodup_cons.mp nt).1
        rw [List.map_map] at mapped
        change u (swap a) :: rest.map (u ∘ swap) = b :: tail
        rw [swapa,ub,mapped]
      · intro x hs0 ht0
        have ea : x ≠ a := fun e => hs0 (e ▸ List.mem_cons_self)
        have eb : x ≠ b := fun e => ht0 (e ▸ List.mem_cons_self)
        have sx : swap x = x := by simp [swap,exchange,ea,eb]
        have clear : x ∉ rest.map swap := by
          intro mem
          obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
          exact hs0 (List.mem_cons_of_mem _ (inj (eq.trans sx.symm) ▸ hy))
        change u (swap x) = x
        rw [sx]
        exact fixed x clear (fun h => ht0 (List.mem_cons_of_mem _ h))

/-- Normalize the entire new line in one permutation. Its image consists
exactly of occupied signature representatives and the prescribed fresh points.
A distinguished unused point outside the selected fresh points is fixed. -/
theorem normalize_extension (rep : (I → Prop) → V)
    (rep_type : ∀ x : V, signature old (rep (signature old x)) = signature old x)
    (linear : ∀ i x y, selected x → selected y → old i x → old i y → x = y)
    (fresh target : List V) (src_nd : fresh.Nodup) (dst_nd : target.Nodup)
    (len : fresh.length = target.length)
    (src_exact : ∀ x, x ∈ fresh ↔ selected x ∧ ∀ i, ¬old i x)
    (dst_empty : ∀ x ∈ target, ∀ i, ¬old i x) :
    ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ i x, old i (f x) ↔ old i x) ∧
      (∀ y, (∃ x, selected x ∧ f x = y) ↔
        (∃ x, selected x ∧ (∃ i, old i x) ∧ rep (signature old x) = y) ∨ y ∈ target) ∧
      (∀ x, (∀ i, ¬ old i x) → x ∉ fresh → x ∉ target → f x = x) := by
  classical
  obtain ⟨p,pp,preserve,marked,inert⟩ := normalize old selected rep rep_type linear
  obtain ⟨q,r,rq,qr,onto,outside⟩ := align_fresh fresh target src_nd dst_nd len
  have qfix (x : V) (present : ∃ i, old i x) : q x = x := by
    obtain ⟨i,hi⟩ := present
    exact outside x (fun h => (src_exact x).mp h |>.2 i hi) (fun h => dst_empty x h i hi)
  have qinject {x y : V} (e : q x = q y) : x = y :=
    (rq x).symm.trans ((congrArg r e).trans (rq y))
  have qpreserve (i : I) (x : V) : old i (q x) ↔ old i x := by
    constructor
    · intro h
      have e : q x = x := qinject (qfix (q x) ⟨i,h⟩)
      exact e ▸ h
    · intro h
      exact (qfix x ⟨i,h⟩).symm ▸ h
  let f (x : V) := q (p x)
  have old_case (x : V) (hx : selected x) (present : ∃ i, old i x) :
      f x = rep (signature old x) := by
    obtain ⟨i,hi⟩ := present
    exact (qfix _ ⟨i,(preserve i x).mpr hi⟩).trans (marked x hx ⟨i,hi⟩)
  have fresh_case (x : V) (hx : x ∈ fresh) : f x = q x :=
    congrArg q (inert x ((src_exact x).mp hx).2)
  refine ⟨f,fun x => p (r x),?_,?_,?_,?_,?_⟩
  · intro x; exact (congrArg p (rq (p x))).trans (pp x)
  · intro x; exact (congrArg q (pp (r x))).trans (qr x)
  · intro i x; exact (qpreserve i (p x)).trans (preserve i x)
  · intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases has : ∃ i, old i x
      · exact Or.inl ⟨x,hx,has,(old_case x hx has).symm⟩
      · have member := (src_exact x).mpr ⟨hx,fun i h => has ⟨i,h⟩⟩
        exact Or.inr (onto ▸ (fresh_case x member).symm ▸ List.mem_map_of_mem member)
    · rintro (⟨x,hx,has,rfl⟩ | h)
      · exact ⟨x,hx,old_case x hx has⟩
      · rw [←onto] at h
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        exact ⟨x,((src_exact x).mp hx).1,fresh_case x hx⟩
  · intro x empty s t
    exact (congrArg q (inert x empty)).trans (outside x s t)

end E19Incidence
end

/- Source module E19Canonical -/
section
/- Comparing multisets of point incidence signatures suffices to certify a
canonical representative of an ordered family of lines. -/
namespace E19Canonical

private theorem lift_perm {V K : Type} (code : V → K) {a b : List K} (perm : a.Perm b) :
    ∀ s : List V, s.map code = a → ∃ t : List V, s.Perm t ∧ t.map code = b := by
  induction perm with
  | nil =>
    intro s eq
    exact ⟨s,List.Perm.refl _,eq⟩
  | cons k p ih =>
    intro s eq
    cases s with
    | nil => simp at eq
    | cons x rest =>
      obtain ⟨h,tail⟩ := List.cons.inj eq
      obtain ⟨t,pt,et⟩ := ih rest tail
      exact ⟨x :: t,pt.cons x,by simp [h,et]⟩
  | swap k l rest =>
    intro s eq
    cases s with
    | nil => simp at eq
    | cons x s =>
      cases s with
      | nil => simp at eq
      | cons y tail =>
        obtain ⟨h,restEq⟩ := List.cons.inj eq
        obtain ⟨j,tailEq⟩ := List.cons.inj restEq
        exact ⟨y::x::tail,List.Perm.swap _ _ _,by simp [h,j,tailEq]⟩
  | trans p q ip iq =>
    intro s hs
    obtain ⟨t,pt,et⟩ := ip s hs
    obtain ⟨u,pu,eu⟩ := iq t et
    exact ⟨u,pt.trans pu,eu⟩

/-- Equality of incidence signatures as multisets, after any chosen ordering
of the lines, yields an isomorphism of the two line families. It fixes every
point outside both listed supports, in particular a common unused hole. -/
theorem represent {I V : Type} (A B : I → V → Prop) (xs ys : List V)
    (dx : xs.Nodup) (dy : ys.Nodup)
    (listedA : ∀ i v, A i v → v ∈ xs) (listedB : ∀ i v, B i v → v ∈ ys)
    (key : (xs.map (E19Incidence.signature A)).Perm (ys.map (E19Incidence.signature B))) :
    ∃ f g : V → V, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ i x, A i x ↔ B i (f x)) ∧ (∀ x, x ∉ xs → x ∉ ys → f x = x) := by
  classical
  obtain ⟨zs,per,eq⟩ := lift_perm (E19Incidence.signature B) key.symm ys rfl
  have len : xs.length = zs.length := by
    simpa using congrArg List.length eq.symm
  obtain ⟨f,g,gf,fg,onto,fix⟩ := E19Incidence.align_fresh xs zs dx (per.nodup_iff.mp dy) len
  have info : (xs.map (E19Incidence.signature A)) = xs.map (E19Incidence.signature B ∘ f) := by
    rw [←List.map_map,onto,eq]
  refine ⟨f,g,gf,fg,?_,?_⟩
  · intro i x
    by_cases inside : x ∈ xs
    · exact Iff.of_eq (congrFun (List.map_inj_left.mp info x inside) i)
    · have outside : f x ∉ ys := by
        intro mem
        have hz := per.mem_iff.mp mem
        rw [←onto] at hz
        obtain ⟨y,hy,e⟩ := List.mem_map.mp hz
        have yx : y = x := (gf y).symm.trans ((congrArg g e).trans (gf x))
        exact inside (yx ▸ hy)
      exact ⟨fun h => (inside (listedA i x h)).elim,fun h => (outside (listedB i _ h)).elim⟩
  · intro x hx hy
    exact fix x hx (fun h => hy (per.mem_iff.mpr h))

end E19Canonical
end

/- Source module EightTransport -/
section
namespace Erdos19.EightTransport

def pack : List Nat → Nat
  | [] => 0
  | x::xs => x+256*pack xs

def digits : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,a => a%256 :: digits n (a/256)

theorem recover (xs : List Nat) (bounded : ∀ x∈xs,x<256) :
    digits xs.length (pack xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := bounded x (by simp)
    have hr : (x+256*pack xs)%256=x := by omega
    have hq : (x+256*pack xs)/256=pack xs := by omega
    simp only [List.length_cons,pack,digits,hr,hq]
    rw [ih (fun y hy => bounded y (by simp [hy]))]

/-- Equality of packed, fixed-length incidence lists is actual equality. -/
theorem pack_injective_on {xs ys : List Nat} (same : xs.length=ys.length)
    (xb : ∀ x∈xs,x<256) (yb : ∀ y∈ys,y<256) (codes : pack xs=pack ys) : xs=ys := by
  calc
    xs = digits xs.length (pack xs) := (recover xs xb).symm
    _ = digits ys.length (pack ys) := by rw [same,codes]
    _ = ys := recover ys yb

def eightBits (a b c d e f g h : Bool) : Nat :=
  (if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+(if d then 8 else 0)+
  (if e then 16 else 0)+(if f then 32 else 0)+(if g then 64 else 0)+(if h then 128 else 0)

private theorem bits_table :
    ∀ a b c d e f g h : Bool, ∀ i : Fin 8,
      (eightBits a b c d e f g h).testBit i.val=[a,b,c,d,e,f,g,h][i.val]! := by
  decide +kernel

def column (F : Fin 8 → Fin 13 → Bool) (v : Fin 13) :=
  eightBits (F 0 v) (F 1 v) (F 2 v) (F 3 v) (F 4 v) (F 5 v) (F 6 v) (F 7 v)

private theorem get_column (F : Fin 8 → Fin 13 → Bool) (v : Fin 13) (i : Fin 8) :
    (column F v).testBit i.val=F i v := by
  unfold column
  rw [bits_table]
  fin_cases i <;> rfl

/-- A marked eight-line normal form supplies an actual two-sided bijection
of the thirteen points, respecting every incidence of every large line. -/
theorem eight_line_point_isomorphism (A B : Fin 8 → Fin 13 → Bool)
    (columns : ((List.finRange 13).map (column A)).Perm
      ((List.finRange 13).map (column B))) :
    ∃ f g : Fin 13 → Fin 13, (∀ v,g (f v)=v) ∧ (∀ v,f (g v)=v) ∧
      (∀ i v,A i v=true ↔ B i (f v)=true) := by
  let decode := fun x : Nat => fun i : Fin 8 => x.testBit i.val=true
  have forms := columns.map decode
  have read (F : Fin 8 → Fin 13 → Bool) :
      decode ∘ column F=E19Incidence.signature (fun i v => F i v=true) := by
    funext v i
    simp only [Function.comp_apply,decode,E19Incidence.signature,get_column]
  rw [List.map_map,List.map_map,read,read] at forms
  obtain ⟨f,g,left,right,incidence,_⟩ := E19Canonical.represent
    (fun i v => A i v=true) (fun i v => B i v=true) (List.finRange 13) (List.finRange 13)
    (List.nodup_finRange _) (List.nodup_finRange _)
    (fun _ v _ => List.mem_finRange v) (fun _ v _ => List.mem_finRange v) forms
  exact ⟨f,g,left,right,incidence⟩

end Erdos19.EightTransport
end

/- Source module EightModelIsomorphism -/
section
namespace Erdos19.EightSearch
open EightExtend EightTransport E19Seven EightColor

private theorem physical_byte : ∀ a b c d e f g h : Bool,
    eightBits a b c d e f g h=promote (promote (sixBits a b c d e f) 64 g) 128 h := by
  decide +kernel

private theorem model_byte : ∀ a b c d e f g h : Bool,eightBits a b c d e f g h=
    [(if a then 2^0 else 0),(if b then 2^1 else 0),(if c then 2^2 else 0),
     (if d then 2^3 else 0),(if e then 2^4 else 0),(if f then 2^5 else 0),
     (if g then 2^6 else 0),(if h then 2^7 else 0)].sum := by decide +kernel

private theorem labels : (List.finRange 13).map Fin.val=List.range 13 := by decide +kernel

/-- A finite-census column witness is a genuine bijection of the original 13
points and model points, after relabeling the eight large lines by the witness. -/
theorem model_incidence_isomorphism (inc : Nat → Nat → Bool) (masks order : List Nat)
    (aligned : (modelColumns masks order).Perm ((List.range 13).map (eightMask inc))) :
    ∃ e : Fin 13 ≃ Fin 13,∀ i : Fin 8,∀ p : Fin 13,
      inc i.val p.val=true ↔ ((order.map fun j => masks[j]!)[i.val]!).testBit (e p).val=true := by
  let rows:=order.map (fun j => masks[j]!)
  let A := fun (i : Fin 8) (p : Fin 13) => inc i.val p.val
  let B := fun (i : Fin 8) (p : Fin 13) => rows[i.val]!.testBit p.val
  have act (p : Fin 13) : column A p=eightMask inc p.val :=
    physical_byte _ _ _ _ _ _ _ _
  have rep (p : Fin 13) : column B p=columnAt rows p.val :=
    model_byte _ _ _ _ _ _ _ _
  have left : (List.finRange 13).map (column A)=(List.range 13).map (eightMask inc) := by
    rw [←labels,List.map_map]
    exact List.map_congr_left (fun p _ => act p)
  have right : (List.finRange 13).map (column B)=modelColumns masks order := by
    unfold modelColumns
    rw [←labels,List.map_map]
    exact List.map_congr_left (fun p _ => rep p)
  obtain ⟨f,g,gf,fg,transport⟩:=eight_line_point_isomorphism A B (by rw [left,right]; exact aligned.symm)
  exact ⟨⟨f,g,gf,fg⟩,transport⟩

theorem registered_eight_colored_model_isomorphism (inc : Nat → Nat → Bool)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈List.range 13,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<8 → ∀ x∈List.range 13,∀ y∈List.range 13,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤(List.range 13).countP (inc i.val) ∧ (List.range 13).countP (inc i.val)≤5)
    (full : ∀ p∈List.range 13,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes (List.range 13) inc).map cost).sum+cost ((List.range 13).countP (inc 6))+
      cost ((List.range 13).countP (inc 7))≤23) :
    ∃ masks order k,(order.Perm (List.range 8)) ∧ (k=10 ∨ k=11) ∧
      (∃ e : Fin 13 ≃ Fin 13,∀ i : Fin 8,∀ p : Fin 13,inc i.val p.val=true ↔
        ((order.map fun j => masks[j]!)[i.val]!).testBit (e p).val=true) ∧
      (∃ paint : Lines masks → Fin k, Proper masks k paint) ∧
      ∀ j,(∃ paint : Lines masks → Fin j, Proper masks j paint) → k≤j := by
  obtain ⟨_,masks,order,k,_,perm,align,n,paint,minimum⟩:=
    registered_eight_optimal_representative (List.range 13) inc List.nodup_range List.length_range
      meet linear sizes full budget
  exact ⟨masks,order,k,perm,n,model_incidence_isomorphism inc masks order align,paint,minimum⟩

end Erdos19.EightSearch
end

/- Source module E19ColorTransport -/
section
/- Pulling an explicit coloring of a canonical block family back to a finite linear space. -/
namespace E19Certificate

abbrev Point := Fin 13
abbrev Block := Finset Point
abbrev Family := Finset Block

def large (L : Family) : Family := L.filter fun b => 3 ≤ b.card

/-- Add every two-point block that is not covered by a large line. -/
def completion (S : Family) : Family :=
  S ∪ Finset.univ.filter (fun b : Block => b.card = 2 ∧ ∀ a ∈ S, ¬ b ⊆ a)

private theorem mem_large {L : Family} {a : Block} :
    a ∈ large L ↔ a ∈ L ∧ 3 ≤ a.card := Finset.mem_filter

private theorem clash {L : Family}
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L) (two : a.card = 2)
    (big : 3 ≤ b.card) : ¬ a ⊆ b := by
  intro sub
  have ne : a ≠ b := by
    intro eq
    rw [eq] at two
    omega
  have bound := linear a ha b hb ne
  rw [Finset.inter_eq_left.mpr sub,two] at bound
  omega

theorem completion_large {L : Family}
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Point, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    completion (large L) = L := by
  classical
  ext a
  constructor
  · intro ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (mem_large.mp h).1
    obtain ⟨two,free⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp two
    obtain ⟨b,hb,hi,hj⟩ := cover i j ne
    have sub : a ⊆ b := by
      rw [eq]
      exact Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩
    by_cases big : 3 ≤ b.card
    · exact False.elim (free b (mem_large.mpr ⟨hb,big⟩) sub)
    · have same : a = b := Finset.eq_of_subset_of_card_le sub (by omega)
      exact same.symm ▸ hb
  · intro ha
    by_cases big : 3 ≤ a.card
    · exact Finset.mem_union_left _ (mem_large.mpr ⟨ha,big⟩)
    · have lo := minimum a ha
      have two : a.card = 2 := by omega
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,fun b hb =>
        clash linear ha (mem_large.mp hb).1 two (mem_large.mp hb).2⟩

private theorem reflects_subset (e : Point ↪ Point) {a b : Block}
    (h : a.map e ⊆ b.map e) : a ⊆ b := by
  intro v hv
  have image : e v ∈ b.map e := h (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
  obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp image
  exact e.injective eq ▸ hw

theorem mapped_mem (e : Point ↪ Point) {L S : Family}
    (form : (large L).image (fun b => b.map e) = S)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {a : Block} (ha : a ∈ L) : a.map e ∈ completion S := by
  classical
  subst S
  by_cases big : 3 ≤ a.card
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,mem_large.mpr ⟨ha,big⟩,rfl⟩)
  · have lo := minimum a ha
    have two : a.card = 2 := by omega
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · simpa using two
    · intro u hu sub
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact clash linear ha (mem_large.mp hv).1 two (mem_large.mp hv).2 (reflects_subset e sub)

def decode (mask : ℕ) : Block := Finset.univ.filter fun v : Point => mask.testBit v.val

/-- Coverage is tested only on the supplied large lines and at most 78 unordered pairs. -/
theorem cover_completion {k : ℕ} {S : Family} (rows : Finset (ℕ × Fin k))
    (big : ∀ b ∈ S, ∃ t ∈ rows, decode t.1 = b)
    (pairs : ∀ i j : Point, i < j → (∀ a ∈ S, ¬ ({i,j} : Block) ⊆ a) →
      ∃ t ∈ rows, decode t.1 = {i,j}) :
    ∀ b ∈ completion S, ∃ t ∈ rows, decode t.1 = b := by
  intro b hb
  rcases Finset.mem_union.mp hb with h | h
  · exact big b h
  obtain ⟨two,free⟩ := (Finset.mem_filter.mp h).2
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact pairs i j lt free
  · have swap : ({j,i} : Block) = {i,j} := Finset.pair_comm _ _
    obtain ⟨t,ht,eq⟩ := pairs j i gt (by rwa [swap])
    exact ⟨t,ht,eq.trans swap⟩

/-- The table need only cover each block; the proof never assumes that masks or rows are unique. -/
theorem color_of_table {k : ℕ} (e : Point ↪ Point) {L S : Family}
    (form : (large L).image (fun b => b.map e) = S)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (rows : Finset (ℕ × Fin k))
    (covered : ∀ b ∈ completion S, ∃ t ∈ rows, decode t.1 = b)
    (sound : ∀ t ∈ rows, ∀ u ∈ rows, t.2 = u.2 → t.1 ≠ u.1 →
      Disjoint (decode t.1) (decode u.1)) :
    ∃ c : L → Fin k, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have rep (A : L) := covered (A.val.map e) (mapped_mem e form minimum linear A.property)
  let row (A : L) := Classical.choose (rep A)
  have spec (A : L) : row A ∈ rows ∧ decode (row A).1 = A.val.map e :=
    Classical.choose_spec (rep A)
  refine ⟨fun A => (row A).2,?_⟩
  intro A B different meet sameColor
  have differentKeys : (row A).1 ≠ (row B).1 := by
    intro eq
    have sameMap := (spec A).2.symm.trans ((congrArg decode eq).trans (spec B).2)
    exact different (Subtype.ext (le_antisymm
      (reflects_subset e sameMap.le) (reflects_subset e sameMap.ge)))
  have dis := sound _ (spec A).1 _ (spec B).1 sameColor differentKeys
  rw [(spec A).2,(spec B).2] at dis
  obtain ⟨v,hv⟩ := meet
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hv
  exact Finset.disjoint_left.mp dis (Finset.mem_map.mpr ⟨v,ha,rfl⟩)
    (Finset.mem_map.mpr ⟨v,hb,rfl⟩)

end E19Certificate
end

/- Source module E19MaskTable -/
section
/- Soundness of the concrete low-bit mask and color tables used for the Fin 13 leaf. -/
namespace E19MaskTable
open E19Certificate

def largeOK (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  largeMasks.all fun m => (table.map Prod.fst).contains m

def pairsOK (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  (List.range 13).all fun i => (List.range i).all fun j =>
    let edge := 2 ^ i + 2 ^ j
    largeMasks.any (fun m => (m &&& edge) == edge) || (table.map Prod.fst).contains edge

def validOK (limit : ℕ) (table : List (ℕ × ℕ)) : Bool :=
  table.all fun a => decide (a.2 < limit) && table.all fun b =>
    a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0

def tableOK (limit : ℕ) (largeMasks : List ℕ) (table : List (ℕ × ℕ)) : Bool :=
  largeOK largeMasks table && pairsOK largeMasks table && validOK limit table

def canon (largeMasks : List ℕ) : Family := (largeMasks.map decode).toFinset

private def entry (t : ℕ × ℕ) : ℕ × Fin 13 := (t.1,⟨t.2 % 13,Nat.mod_lt _ (by decide)⟩)

private theorem decode_and (m n : ℕ) : decode (m &&& n) = decode m ∩ decode n := by
  ext v
  simp [decode,Nat.testBit_and]

private theorem decode_pair (i j : Point) (ij : i < j) :
    decode (2^j.val + 2^i.val) = {i,j} := by
  have allPairs : ∀ a b : Fin 13, a < b → decode (2^b.val + 2^a.val) = {a,b} := by decide +kernel
  exact allPairs i j ij

theorem table_sound (limit : ℕ) (cap : limit ≤ 13) (masks : List ℕ) (table : List (ℕ × ℕ))
    (checked : tableOK limit masks table = true) (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun b => b.map e) = canon masks)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have good : largeOK masks table = true ∧ pairsOK masks table = true ∧
      validOK limit table = true := by
    simpa only [tableOK,Bool.and_eq_true,and_assoc] using checked
  let rows := (table.map entry).toFinset
  have lookup (m : ℕ) (hm : m ∈ table.map Prod.fst) : ∃ t ∈ rows, decode t.1 = decode m := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact ⟨entry t,List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩),rfl⟩
  have fact (a : ℕ × ℕ) (ha : a ∈ table) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good.2.2 a ha)
  apply color_of_table e form minimum linear rows
  · apply cover_completion
    · intro b hb
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact lookup _ (List.contains_iff_mem.mp (List.all_eq_true.mp good.1 m hm))
    · intro i j ij free
      let edge := 2^j.val + 2^i.val
      have pair := List.all_eq_true.mp (List.all_eq_true.mp good.2.1 j.val
        (List.mem_range.mpr j.isLt)) i.val (List.mem_range.mpr ij)
      rcases Bool.or_eq_true_iff.mp pair with inside | used
      · obtain ⟨m,hm,hme⟩ := List.any_eq_true.mp inside
        have me : m &&& edge = edge := beq_iff_eq.mp hme
        have inclusion := decode_and m edge
        rw [me] at inclusion
        have largeLine : decode m ∈ canon masks :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
        apply False.elim (free (decode m) largeLine ?_)
        rw [←decode_pair i j ij]
        intro v hv
        exact (Finset.mem_inter.mp (inclusion ▸ hv)).1
      · obtain ⟨t,ht,eq⟩ := lookup edge (List.contains_iff_mem.mp used)
        exact ⟨t,ht,eq.trans (decode_pair i j ij)⟩
  · intro t ht u hu same different
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have lowA : a.2 < 13 := (of_decide_eq_true (fact a ha).1).trans_le cap
    have lowB : b.2 < 13 := (of_decide_eq_true (fact b hb).1).trans_le cap
    have rawEq := congrArg Fin.val same
    change a.2 % 13 = b.2 % 13 at rawEq
    rw [Nat.mod_eq_of_lt lowA,Nat.mod_eq_of_lt lowB] at rawEq
    have neq : a.1 ≠ b.1 := different
    have ok := List.all_eq_true.mp (fact a ha).2 b hb
    have zero : a.1 &&& b.1 = 0 := by
      simpa [neq,rawEq] using ok
    have dis := decode_and a.1 b.1
    rw [zero] at dis
    have empty : decode 0 = ∅ := by ext v; simp [decode]
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    have mem : v ∈ decode a.1 ∩ decode b.1 := Finset.mem_inter.mpr ⟨hva,hvb⟩
    rw [←dis,empty] at mem
    exact Finset.notMem_empty v mem

end E19MaskTable
end

/- Source module E19PackedSound -/
section
/- From a compact checked coloring to the exact conclusion of the registered Fin 13 leaf. -/
namespace E19Packed
open E19Certificate

theorem coloring_of_packed (limit : ℕ) (cap : limit ≤ 13) (row : List ℕ × ℕ)
    (ok : good limit row = true) (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun a => a.map e) = E19MaskTable.canon row.1)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19MaskTable.table_sound limit cap row.1 (unpack (keys row.1) row.2) ok e form minimum linear

theorem six_seven_model_coloring (row : List ℕ × ℕ) (mem : row ∈ sixSeven)
    (e : Point ↪ Point) {L : Family}
    (form : (large L).image (fun a => a.map e) = E19MaskTable.canon row.1)
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  coloring_of_packed 12 (by decide) row (List.all_eq_true.mp sixSeven_checked row mem)
    e form minimum linear

end E19Packed
end

/- Source module EightPhysicalColor -/
section
namespace Erdos19.EightSearch
open E19Seven E19Certificate

private theorem in_order (masks order : List Nat) (eight : masks.length=8)
    (per : order.Perm (List.range 8)) :
    (order.map fun j => masks[j]!).Perm masks := by
  have base : (List.range masks.length).map (fun j => masks[j]!)=masks := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [getElem!_pos _ i h2]
  have perm:=per.map (fun j => masks[j]!)
  rw [←eight,base] at perm
  exact perm

/-- Equality of point membership for the ordered eight lines identifies
the whole large-line family, including its canonical unordered presentation. -/
theorem large_family_form {L : Family} (label : Fin 8 ≃ ↥(large L))
    (inc : Nat → Nat → Bool)
    (read : ∀ i : Fin 8,∀ p : Point,inc i.val p.val=true ↔ p∈(label i).val)
    (masks order : List Nat) (eight : masks.length=8) (per : order.Perm (List.range 8))
    (e : Point ≃ Point)
    (lines : ∀ i : Fin 8,∀ p : Point,inc i.val p.val=true ↔
      ((order.map fun j => masks[j]!)[i.val]!).testBit (e p).val=true) :
    (large L).image (fun block => block.map e.toEmbedding)=E19MaskTable.canon masks := by
  classical
  let ordered:=order.map fun j => masks[j]!
  have same : ordered.Perm masks:=in_order masks order eight per
  have len : ordered.length=8 := same.length_eq.trans eight
  have each (i : Fin 8) : (label i).val.map e.toEmbedding=decode (ordered[i.val]!) := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(lines i q).mp ((read i q).mpr hq)⟩
    · intro h
      have b : ordered[i.val]!.testBit (e (e.symm p)).val=true := by
        simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp h).2
      exact Finset.mem_map.mpr ⟨e.symm p,(read i _).mp ((lines i _).mpr b),e.apply_symm_apply p⟩
  ext t
  constructor
  · intro ht
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp ht
    let i:=label.symm ⟨b,hb⟩
    have eq : (label i).val=b := congrArg Subtype.val (label.apply_symm_apply ⟨b,hb⟩)
    have index : i.val<ordered.length := by rw [len]; exact i.isLt
    have omem : ordered[i.val]!∈ordered := by
      rw [getElem!_pos _ i.val index]
      exact List.getElem_mem index
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨_,same.mem_iff.mp omem,?_⟩
    rw [←eq]
    exact (each i).symm
  · intro ht
    obtain ⟨m,hm,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨j,jlt,atj⟩:=List.mem_iff_getElem.mp (same.mem_iff.mpr hm)
    let i : Fin 8:=⟨j,by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨(label i).val,(label i).property,?_⟩
    rw [each]
    have value : ordered[i.val]! = m := by
      change ordered[j]! = m
      rw [getElem!_pos _ j jlt]
      exact atj
    rw [value]

/-- The inspected finite census yields exactly the 13-color conclusion in
the registered Erdős 19 statement for eight-row inputs with a labelled six-clique. -/
theorem color_registered_eight {L : Family} (label : Fin 8 ≃ ↥(large L)) (inc : Nat → Nat → Bool)
    (read : ∀ i : Fin 8,∀ p : Point,inc i.val p.val=true ↔ p∈(label i).val)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L,∀ b∈L,a≠b → (a∩b).card≤1)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈List.range 13,inc i p=true ∧ inc j p=true)
    (earlier : ∀ i j : Nat,i<j → j<8 → ∀ x∈List.range 13,∀ y∈List.range 13,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤(List.range 13).countP (inc i.val) ∧ (List.range 13).countP (inc i.val)≤5)
    (full : ∀ p∈List.range 13,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes (List.range 13) inc).map cost).sum+cost ((List.range 13).countP (inc 6))+
      cost ((List.range 13).countP (inc 7))≤23) :
    ∃ c : L → Fin 13, ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B := by
  obtain ⟨idx,masks,order,present,per,aligned⟩:=registered_eight_models (List.range 13) inc
    List.nodup_range List.length_range meet earlier sizes full budget
  obtain ⟨e,transport⟩:=model_incidence_isomorphism inc masks order aligned
  obtain ⟨k,code,cap,good⟩:=catalogue_packed_entry present
  exact E19Packed.coloring_of_packed k cap (masks,code) good e.toEmbedding
    (large_family_form label inc read masks order (catalogue_model_length present) per e transport)
    minimum linear

end Erdos19.EightSearch
end

/- Source module E19PairBudget -/
section
/- The pair budget for a finite linear space, and consequences for the Fin 13 census. -/
namespace E19PairBudget
open Finset
open scoped BigOperators

theorem total_pairs {n : ℕ} (L : Finset (Finset (Fin n)))
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin n, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    ∑ b ∈ L, b.card.choose 2 = n.choose 2 := by
  classical
  have disjoint : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro p pa pb
    obtain ⟨sa,two⟩ := Finset.mem_powersetCard.mp pa
    obtain ⟨sb,_⟩ := Finset.mem_powersetCard.mp pb
    have sub : p ⊆ a ∩ b := fun v hv => Finset.mem_inter.mpr ⟨sa hv,sb hv⟩
    have le := Finset.card_le_card sub
    have bound := linear a ha b hb ne
    omega
  have allPairs : L.biUnion (fun b => b.powersetCard 2) = (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨b,_,inB⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp inB).2⟩
    · intro hp
      have two := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
      obtain ⟨b,hb,hi,hj⟩ := cover i j ne
      apply Finset.mem_biUnion.mpr
      exact ⟨b,hb,Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩,two⟩⟩
  have count := congrArg Finset.card allPairs
  simpa only [Finset.card_biUnion disjoint,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using count

def cost (b : Finset (Fin 13)) := b.card.choose 2 - 1

theorem savings (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b) + L.card = 78 := by
  classical
  have removeDoubles : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b = ∑ b ∈ L, cost b := by
    apply Finset.sum_filter_of_ne
    intro b hb nonzero
    have lower := minimum b hb
    by_contra! small
    have two : b.card = 2 := by omega
    exact nonzero (by simp [cost,two])
  have term (b : Finset (Fin 13)) (hb : b ∈ L) : cost b + 1 = b.card.choose 2 := by
    have pos := Nat.choose_pos (minimum b hb)
    unfold cost
    omega
  calc
    _ = (∑ b ∈ L, cost b) + ∑ _b ∈ L, 1 := by simp [removeDoubles]
    _ = ∑ b ∈ L, (cost b + 1) := Finset.sum_add_distrib.symm
    _ = ∑ b ∈ L, b.card.choose 2 := Finset.sum_congr rfl term
    _ = 78 := (total_pairs L linear cover).trans (by decide)

theorem budget_23 (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (size : 55 ≤ L.card) : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b ≤ 23 := by
  have exactTotal := savings L minimum linear cover
  omega

theorem six_size_sum (S : Finset (Finset (Fin 13)))
    (small : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5)
    (six : S.card = 6) (budget : ∑ b ∈ S, cost b ≤ 23) :
    ∑ b ∈ S, b.card ≤ 21 := by
  have each {r : ℕ} (lo : 3 ≤ r) (hi : r ≤ 5) : 3*r ≤ r.choose 2 - 1 + 7 := by
    interval_cases r <;> decide
  have linearBound : 3 * (∑ b ∈ S, b.card) ≤ (∑ b ∈ S, cost b) + 42 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ b ∈ S, (cost b + 7) :=
        Finset.sum_le_sum fun b hb => each (small b hb).1 (small b hb).2
      _ = _ := by simp [Finset.sum_add_distrib,six]
  omega

/-- An exact accounting of the departure from the all-triple cost. -/
theorem profile (S : Finset (Finset (Fin 13)))
    (sizes : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) :
    ∑ b ∈ S, cost b = 2*S.card + 3*(S.filter (fun b => b.card=4)).card +
      7*(S.filter (fun b => b.card=5)).card := by
  classical
  have per {r : ℕ} (lo : 3 ≤ r) (hi : r ≤ 5) :
      r.choose 2 - 1 = 2 + (if r=4 then 3 else 0) + (if r=5 then 7 else 0) := by
    interval_cases r <;> decide
  have sumTest (r v : ℕ) :
      (∑ b ∈ S, if b.card=r then v else 0) = v*(S.filter (fun b => b.card=r)).card := by
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  calc
    _ = ∑ b ∈ S, (2 + (if b.card=4 then 3 else 0) + (if b.card=5 then 7 else 0)) :=
      Finset.sum_congr rfl (fun b hb => per (sizes b hb).1 (sizes b hb).2)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumTest,sumTest]; simp [Nat.mul_comm]

theorem eleven_all_triples (S : Finset (Finset (Fin 13)))
    (sizes : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5) (count : S.card = 11)
    (budget : ∑ b ∈ S, cost b ≤ 23) : ∀ b ∈ S, b.card = 3 := by
  classical
  have eq := profile S sizes
  rw [count] at eq
  intro b hb
  have interval := sizes b hb
  by_cases four : b.card = 4
  · have positive : 0 < (S.filter (fun u => u.card=4)).card :=
      Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,four⟩⟩
    omega
  by_cases five : b.card = 5
  · have positive : 0 < (S.filter (fun u => u.card=5)).card :=
      Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,five⟩⟩
    omega
  omega

end E19PairBudget
end

/- Source module SevenMarkedIncidence -/
section
namespace E19Seven

def markedPoints (points : List Nat) (old : Nat → Nat) (on : Nat → Bool) :=
  points.filter (fun p => on p && (old p != 0))

theorem observed_marked (points : List Nat) (old : Nat → Nat) (on : Nat → Bool)
    (bound : ∀ p∈points,old p<64) :
    (splitColumns (points.map (addSeventh old on))).marked =
      (markedPoints points old on).map old := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    have small := bound p (by simp)
    have step := ih (fun x hx=>bound x (by simp [hx]))
    cases choice : on p with
    | false => simpa [addSeventh,markedPoints,choice,splitColumns,small] using step
    | true =>
      by_cases zero : old p=0
      · simpa [addSeventh,markedPoints,choice,splitColumns,zero] using step
      · have lower : ¬64+old p<64 := by omega
        have other : 64+old p≠64 := by omega
        simpa [addSeventh,markedPoints,choice,splitColumns,zero,lower,other] using congrArg (old p::·) step

private theorem mask_overlap : ∀ a b : Fin 64, a.val &&& b.val ≠ 0 →
    ∃ i : Fin 6, a.val.testBit i.val=true ∧ b.val.testBit i.val=true := by
  intro a b nonzero
  obtain ⟨i,hit⟩:=Nat.exists_testBit_of_ne_zero nonzero
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  have small : i<6 := by
    by_cases h : i<6
    · exact h
    · have grow : 2^6 ≤ (2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
      have lt : a.val<2^i := Nat.lt_of_lt_of_le a.isLt grow
      have low:=Nat.testBit_lt_two_pow lt
      rw [low] at hit
      cases hit.1
  exact ⟨⟨i,small⟩,hit⟩

private theorem share_first (inc : Nat → Nat → Bool) (p q : Nat)
    (over : signature inc p &&& signature inc q ≠ 0) :
    ∃ i : Fin 6, inc i.val p=true ∧ inc i.val q=true := by
  obtain ⟨i,hp,hq⟩ := mask_overlap ⟨_,signature_range inc p⟩ ⟨_,signature_range inc q⟩ over
  exact ⟨i,(signature_bit inc p i.val i.isLt) ▸ hp,(signature_bit inc q i.val i.isLt) ▸ hq⟩

private theorem distinct_image (ps : List Nat) (old : Nat → Nat) (nd : ps.Nodup)
    (inj : ∀ x∈ps,∀ y∈ps,old x=old y → x=y) : (ps.map old).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have tail := List.nodup_cons.mp nd
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail.2 (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))⟩
    intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    have same := inj p (by simp) y (by simp [hy]) eq.symm
    exact tail.1 (same.symm ▸ hy)

/-- No two intersections with the seventh line use a common earlier line.
In particular nonzero promoted signatures are distinct. -/
theorem actual_marking_separate (points : List Nat) (inc : Nat → Nat → Bool)
    (on : Nat → Bool) (nd : points.Nodup)
    (linear : ∀ i : Fin 6, ∀ p∈points, ∀ q∈points,
      on p=true → on q=true → inc i.val p=true → inc i.val q=true → p=q) :
    let m := (splitColumns (points.map (addSeventh (signature inc) on))).marked
    m.Nodup ∧ ∀ a∈m,∀ b∈m,a≠b → a &&& b=0 := by
  rw [observed_marked points (signature inc) on (fun p _=>signature_range inc p)]
  let marked := markedPoints points (signature inc) on
  have member {p : Nat} (h : p∈marked) :
      p∈points ∧ on p=true ∧ signature inc p≠0 := by
    simpa [marked,markedPoints] using h
  have share {p q : Nat} (hp : p∈marked) (hq : q∈marked)
      (over : signature inc p &&& signature inc q ≠ 0) : p=q := by
    obtain ⟨i,ip,iq⟩ := share_first inc p q over
    obtain ⟨mem,op,_⟩:=member hp
    obtain ⟨mem',oq,_⟩:=member hq
    exact linear i p mem q mem' op oq ip iq
  constructor
  · apply distinct_image marked _ (nd.filter _)
    intro p hp q hq same
    apply share hp hq
    rw [same,Nat.and_self]
    exact (member hq).2.2
  · intro a ha b hb ne
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    by_cases over : signature inc p &&& signature inc q=0
    · exact over
    · exact False.elim (ne (congrArg (signature inc) (share hp hq over)))

end E19Seven
end

/- Source module SevenOptions -/
section
namespace E19Seven

private theorem selectable_sublist (indices counts : List Nat) :
    (indices.filterMap (fun i => if 0<counts[i]! then some (2^i) else none)).Sublist
      (indices.map fun i => 2^i) := by
  induction indices with
  | nil => exact List.Sublist.refl []
  | cons a xs ih =>
    by_cases h : 0<counts[a]!
    · simp only [List.filterMap_cons,if_pos h,List.map_cons]
      exact ih.cons_cons (2^a)
    · simp only [List.filterMap_cons,if_neg h,List.map_cons]
      exact ih.cons (2^a)

theorem options_distinct (core counts : List Nat) (nd : core.Nodup)
    (high : ∀ m∈core,m∈highSites) : (options core counts).Nodup := by
  let codes : List Nat := (List.range 6).map (fun i=>2^i)
  let parts := (List.range 6).filterMap (fun i=>if 0<counts[i]! then some (2^i) else none)
  have sub : parts.Sublist codes := selectable_sublist _ _
  have unique : codes.Nodup := by decide +kernel
  have dis : codes.all (fun p=>decide (p∉highSites))=true := by decide +kernel
  apply List.pairwise_append.mpr
  refine ⟨nd,unique.sublist sub,?_⟩
  intro a ha b hb same
  exact (of_decide_eq_true (List.all_eq_true.mp dis b (sub.subset hb))) (same ▸ high a ha)

theorem base_in_options (core counts : List Nat) :
    ∀ m∈baseSites core counts,m∈options core counts := by
  intro m hm
  obtain c|l:=List.mem_append.mp hm
  · exact List.mem_append_left _ c
  · obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp l
    obtain ⟨positive,equal⟩:=List.mem_replicate.mp hm
    apply List.mem_append_right
    apply List.mem_filterMap.mpr
    refine ⟨i,hi,?_⟩
    rw [if_pos (Nat.zero_lt_of_ne_zero positive),equal]

end E19Seven
end

/- Source module SevenComplete -/
section
namespace E19Seven

/-- The finite rank-seven search covers every labelled thirteen-point
incidence system satisfying the geometric hypotheses. Its hypotheses use
only point and line incidence, measured line sizes, and the pair budget. -/
theorem registered_geometry_visited (points : List Nat) (inc : Nat → Nat → Bool)
    (on : Nat → Bool) (distinct : points.Nodup) (card : points.length=13)
    (meet : ∀ i j : Nat, i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (firstLin : ∀ i j : Nat, i<j → j<6 → ∀ x∈points, ∀ y∈points,
       inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (lastLin : ∀ i : Fin 6, ∀ x∈points, ∀ y∈points,
       on x=true → on y=true → inc i.val x=true → inc i.val y=true → x=y)
    (full : ∀ p∈points, signature inc p=0 → on p=true)
    (earlier : ∀ i : Fin 6,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (last : 3≤points.countP on ∧ points.countP on≤5)
    (budget : ((earlierSizes points inc).map cost).sum + cost (points.countP on)≤23) :
    ∃ cols∈sevenColumns,cols.Perm (points.map (addSeventh (signature inc) on)) := by
  let old := signature inc
  let before := occupiedBase points old
  let low := before.filter (fun x=>!(decide (x∈highSites)))
  let counts := multiplicities low
  let actual := points.map (addSeventh old on)
  obtain ⟨core,found,types⟩ := geometric_six_clique points inc (Nat.le_of_eq card) meet firstLin
  have separate : ∀ x∈points,∀ y∈points,∀ q,q∈pairCells (old x) → q∈pairCells (old y) → x=y := by
    intro x hx y hy q xHit yHit
    have range := List.mem_range.mp (geometric_pair_range (signature_range inc x) xHit)
    have pairBound : ∀ j : Fin 15,(linePairs[j.val]!).1<(linePairs[j.val]!).2 ∧
       (linePairs[j.val]!).2<6 := by decide +kernel
    obtain ⟨lt,hi⟩:=pairBound ⟨q,range⟩
    obtain ⟨xi,xj⟩:=(signature_pair inc x q range).mp xHit
    obtain ⟨yi,yj⟩:=(signature_pair inc y q range).mp yHit
    exact firstLin _ _ lt hi x hx y hy xi xj yi yj
  have fullHigh : core.Perm (before.filter (fun x=>decide (x∈highSites))) := by
    rw [occupied_high,←intersection_multiset points old distinct separate]
    exact types
  have bounded : ∀ x∈before,x≠0 ∧ x<64 := by
    intro x hx
    obtain ⟨mem,nonzero⟩:=List.mem_filter.mp hx
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp mem
    exact ⟨by simpa using nonzero,signature_range inc p⟩
  have base : (baseSites core counts).Perm before := base_recovers before core bounded fullHigh
  have split := observed_base points old on (fun p _=>signature_range inc p) full
  have marked := actual_marking_separate points inc on distinct lastLin
  have physical := base.trans split
  have many : actual.length=13 := by simpa [actual] using card
  have out := observed_outside core counts actual many physical
  have occupied : (baseSites core counts).length≤13 := by
    have eq:=physical.length_eq
    simp only [List.length_append] at eq
    have n:=split_size actual
    change (baseSites core counts).length=(splitColumns actual).marked.length+
      (splitColumns actual).unmarked.length at eq
    omega
  have exactCost := measured_costs core low points inc base
  have lastSize := measured_last_size points old on (fun p _=>signature_range inc p)
  have limit : 2≤cost (points.countP on) := last_cost_min _ last.1 last.2
  have previous : spentCost core counts+2≤23 := by
    change spentCost core (multiplicities low)+2≤23
    rw [exactCost]
    omega
  have unique : core.Nodup := types.nodup_iff.mpr (distinctRows_nodup _)
  have high : ∀ p∈core,p∈highSites := fun p hp=>
    ((type_mem points old p).mp (types.mem_iff.mp hp)).2
  refine geometry_plan_coverage core counts actual found (fits_from_geometry core low points inc base earlier)
    occupied previous (options_distinct core counts unique high) marked.1 ?_ marked.2 physical out ?_ ?_ ?_
  · intro p hp
    apply base_in_options core counts p
    exact physical.mem_iff.mpr (List.mem_append_left _ hp)
  · rw [lastSize]
    exact last.1
  · rw [lastSize]
    exact last.2
  · change spentCost core (multiplicities low)+cost
       ((splitColumns actual).marked.length+(splitColumns actual).newPoints)≤23
    rw [exactCost,lastSize]
    exact budget

end E19Seven
end

/- Source module SevenFinGeometry -/
section
namespace E19Seven.FinGeometry

abbrev Point := Fin 13
abbrev Block := Finset Point

def pt (n : Nat) : Point := ⟨n%13,Nat.mod_lt _ (by decide)⟩
def six (n : Nat) : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩

@[simp] theorem pt_val (v : Point) : pt v.val=v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
@[simp] theorem six_val (i : Fin 6) : six i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def first (lines : Fin 6 → Block) (i p : Nat) : Bool := decide (pt p∈lines (six i))
def seventh (line : Block) (p : Nat) : Bool := decide (pt p∈line)

theorem count_line (b : Block) :
    (List.range 13).countP (fun p => decide (pt p∈b))=b.card := by
  classical
  have all : (List.finRange 13).toFinset=(Finset.univ : Finset Point) := by ext v; simp
  have nd : (List.finRange 13).Nodup := by decide +kernel
  have eq := nd.card_eq_countP (P:=fun v=>v∈b)
  rw [all] at eq
  have filt : (Finset.univ.filter (fun v : Point=>v∈b))=b := by ext v; simp
  rw [filt] at eq
  have range : (List.finRange 13).map Fin.val=List.range 13 := by decide +kernel
  rw [←range,List.countP_map]
  simpa [Function.comp_def] using eq.symm

private theorem asNat_eq {x y : Nat} (hx : x∈List.range 13) (hy : y∈List.range 13)
    (same : pt x=pt y) : x=y := by
  have a:=congrArg Fin.val same
  simpa [pt,Nat.mod_eq_of_lt (List.mem_range.mp hx),Nat.mod_eq_of_lt (List.mem_range.mp hy)] using a

private theorem point_unique (A B : Block) {x y : Point} (cap : (A∩B).card≤1)
    (ax : x∈A) (bx : x∈B) (ay : y∈A) (by' : y∈B) : x=y :=
  Finset.card_le_one.mp cap x (Finset.mem_inter.mpr ⟨ax,bx⟩) y (Finset.mem_inter.mpr ⟨ay,by'⟩)

theorem finite_seven_visited (rows : Fin 6 → Block) (last : Block)
    (clique : ∀ i j : Fin 6,i≠j → (rows i ∩ rows j).Nonempty)
    (linear : ∀ i j : Fin 6,i≠j → (rows i ∩ rows j).card≤1)
    (cross : ∀ i : Fin 6,(rows i ∩ last).card≤1)
    (full : ∀ p : Point,p∈last ∨ ∃ i : Fin 6,p∈rows i)
    (sizes : ∀ i : Fin 6,3≤(rows i).card ∧ (rows i).card≤5)
    (lastSize : 3≤last.card ∧ last.card≤5)
    (budget : ((List.range 6).map (fun i=>cost (rows (six i)).card)).sum+
       cost last.card≤23) :
    ∃ cols∈sevenColumns,cols.Perm ((List.range 13).map (addSeventh (signature (first rows)) (seventh last))) := by
  classical
  have diff {i j : Nat} (lt : i<j) (hi : j<6) : six i≠six j := by
    intro same
    have e := congrArg Fin.val same
    simp [six,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (Nat.lt_trans lt hi)] at e
    omega
  have counts (i : Nat) : (List.range 13).countP (first rows i)=(rows (six i)).card := count_line _
  apply registered_geometry_visited (List.range 13) (first rows) (seventh last)
    List.nodup_range (by simp)
  · intro i j lt hi
    obtain ⟨v,hv⟩:=clique _ _ (diff lt hi)
    obtain ⟨a,b⟩:=Finset.mem_inter.mp hv
    exact ⟨v.val,List.mem_range.mpr v.isLt,by simpa [first] using a,by simpa [first] using b⟩
  · intro i j lt hi x hx y hy xi xj yi yj
    exact asNat_eq hx hy (point_unique _ _ (linear _ _ (diff lt hi)) (of_decide_eq_true xi)
      (of_decide_eq_true xj) (of_decide_eq_true yi) (of_decide_eq_true yj))
  · intro i x hx y hy ox oy ix iy
    have cap := cross (six i.val)
    exact asNat_eq hx hy (point_unique _ _ cap (of_decide_eq_true ix) (of_decide_eq_true ox)
       (of_decide_eq_true iy) (of_decide_eq_true oy))
  · intro p _ zero
    obtain hl|⟨i,hb⟩:=full (pt p)
    · exact decide_eq_true hl
    · have b:=signature_bit (first rows) p i.val i.isLt
      rw [zero] at b
      simp [first,hb] at b
  · intro i
    simpa [counts] using sizes i
  · simpa [seventh,count_line] using lastSize
  · simpa [earlierSizes,List.map_map,Function.comp_def,counts,seventh,count_line] using budget

end E19Seven.FinGeometry
end

/- Source module EightFinFamily -/
section
namespace Erdos19.EightSearch
open E19Certificate E19Seven

private def ix (n : Nat) : Fin 8 := ⟨n%8,Nat.mod_lt _ (by decide)⟩

private theorem ix_of_val (i : Fin 8) : ix i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem sum_eight (f : Fin 8 → Nat) :
    ((List.range 6).map (fun i => f (ix i))).sum+f 6+f 7=∑ i : Fin 8,f i := by
  change (f 0+(f 1+(f 2+(f 3+(f 4+(f 5+0))))))+f 6+f 7=_
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ac_rfl

/-- Eight large lines with a specified six-clique satisfy the registered
coloring conclusion using only the original finite-linear-space hypotheses. -/
theorem color_eight_with_six_clique (L : Family) (label : Fin 8 ≃ ↥(large L))
    (clique : ∀ i j : Fin 8,i.val<6 → j.val<6 → i≠j →
      ((label i).val∩(label j).val).Nonempty)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L,∀ b∈L,a≠b → (a∩b).card≤1)
    (cover : ∀ i j : Point,i≠j → ∃ a∈L,i∈a ∧ j∈a)
    (many : 55≤L.card) (cap : ∀ a∈L,a.card≤5)
    (support : ((large L).biUnion id).card=13) :
    ∃ c : L → Fin 13, ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B := by
  classical
  let rows:=fun i : Fin 8 => (label i).val
  let inc:=fun i p : Nat => decide (E19Seven.FinGeometry.pt p∈rows (ix i))
  have read (i : Fin 8) (p : Point) : inc i.val p.val=true ↔ p∈(label i).val := by
    simp [inc,rows,ix_of_val]
  have range (i : Fin 8) := Finset.mem_filter.mp (label i).property
  have count (i : Nat) : (List.range 13).countP (inc i)=(rows (ix i)).card :=
    E19Seven.FinGeometry.count_line _
  have sizes (i : Fin 8) : 3≤(rows i).card ∧ (rows i).card≤5 :=
    ⟨(range i).2,cap _ (range i).1⟩
  have ix_val {i : Nat} (h : i<8) : (ix i).val=i := Nat.mod_eq_of_lt h
  have diff {i j : Nat} (lt : i<j) (hi : j<8) : ix i≠ix j := by
    intro e
    have same:=congrArg Fin.val e
    rw [ix_val (Nat.lt_trans lt hi),ix_val hi] at same
    omega
  have total : (large L).biUnion id=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa only [support,Finset.card_univ,Fintype.card_fin])
  have physical := E19PairBudget.budget_23 L minimum linear cover many
  have each (i : Fin 8) : E19Seven.cost (rows i).card=E19PairBudget.cost (rows i) := by
    obtain ⟨lo,hi⟩:=sizes i
    have cases : (rows i).card=3 ∨ (rows i).card=4 ∨ (rows i).card=5 := by omega
    rcases cases with h|h|h <;> simp only [E19PairBudget.cost,h] <;> decide
  have ordered : (∑ i : Fin 8,E19Seven.cost (rows i).card)≤23 := by
    calc
      _ = ∑ i : Fin 8,E19PairBudget.cost (rows i) := Finset.sum_congr rfl (fun i _ => each i)
      _ = ∑ a : ↥(large L),E19PairBudget.cost a.val := Equiv.sum_comp label _
      _ = ∑ b∈large L,E19PairBudget.cost b :=
        (Finset.sum_subtype (large L) (fun _ => Iff.rfl) E19PairBudget.cost).symm
      _ ≤ 23 := physical
  apply color_registered_eight label inc read minimum linear
  · intro i j lt hi
    have hj : j<8 := by omega
    have hi' : i<8 := by omega
    obtain ⟨v,hv⟩:=clique (ix i) (ix j) (by rw [ix_val hi']; omega)
      (by rw [ix_val hj]; exact hi) (diff lt hj)
    obtain ⟨inI,inJ⟩:=Finset.mem_inter.mp hv
    exact ⟨v.val,List.mem_range.mpr v.isLt,by simpa [inc,rows] using inI,
      by simpa [inc,rows] using inJ⟩
  · intro i j lt hi x hx y hy ax bx ay by'
    have d : rows (ix i)≠rows (ix j) :=
      fun h => diff lt hi (label.injective (Subtype.ext h))
    have bound:=linear _ (range (ix i)).1 _ (range (ix j)).1 d
    have equal:=Finset.card_le_one.mp bound _ (Finset.mem_inter.mpr
      ⟨of_decide_eq_true ax,of_decide_eq_true bx⟩) _ (Finset.mem_inter.mpr
      ⟨of_decide_eq_true ay,of_decide_eq_true by'⟩)
    simpa [E19Seven.FinGeometry.pt,Nat.mod_eq_of_lt (List.mem_range.mp hx),
      Nat.mod_eq_of_lt (List.mem_range.mp hy)] using congrArg Fin.val equal
  · intro i
    simpa only [count,ix_of_val] using sizes i
  · intro p _
    have hit : E19Seven.FinGeometry.pt p∈(large L).biUnion id := total ▸ Finset.mem_univ _
    obtain ⟨a,ha,member⟩:=Finset.mem_biUnion.mp hit
    let i:=label.symm ⟨a,ha⟩
    have equal : rows i=a := congrArg Subtype.val (label.apply_symm_apply ⟨a,ha⟩)
    refine ⟨i.val,i.isLt,?_⟩
    simpa [inc,ix_of_val,equal] using member
  · have s:=sum_eight (fun i => E19Seven.cost (rows i).card)
    simpa only [earlierSizes,List.map_map,Function.comp_def,count] using (s.le.trans ordered)

end Erdos19.EightSearch
end

/- Source module EightFullSupport -/
section
namespace Erdos19.EightSearch
open scoped BigOperators
open Erdos19.EightGraph E19Certificate

private theorem family_union {L : Family} (label : Vertex ≃ ↥(large L)) :
    unionOf (fun i => (label i).val)=(large L).biUnion id := by
  ext x
  simp only [unionOf,Finset.mem_biUnion,Finset.mem_univ,true_and,id_eq]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(label i).val,(label i).property,hi⟩
  · rintro ⟨b,hb,member⟩
    refine ⟨label.symm ⟨b,hb⟩,?_⟩
    simpa only [label.apply_symm_apply] using member

private theorem transfer_five {L : Family} (label : Vertex ≃ ↥(large L))
    (five : FiveColorable (fun i => (label i).val)) :
    ∃ c : ↥(large L) → Fin 5,∀ A B : ↥(large L),A≠B →
      (A.val∩B.val).Nonempty → c A≠c B := by
  obtain ⟨color,proper⟩:=five
  refine ⟨fun A=>color (label.symm A),?_⟩
  intro A B different meet
  exact proper _ _ (fun h => different (label.symm.injective h))
    (by simpa only [label.apply_symm_apply] using meet)

/-- The thirteen-color conclusion for exactly eight large lines on all thirteen
points, with the registered size/pair constraints and no five-coloring of large
lines. The six-clique used for the geometric census is derived internally. -/
theorem color_eight_full_support (L : Family) (eight : (large L).card=8)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L,∀ b∈L,a≠b → (a∩b).card≤1)
    (cover : ∀ i j : Point,i≠j → ∃ a∈L,i∈a ∧ j∈a)
    (many : 55≤L.card) (cap : ∀ a∈L,a.card≤5)
    (support : ((large L).biUnion id).card=13)
    (noFive : ¬∃ c : ↥(large L) → Fin 5,∀ A B : ↥(large L),A≠B →
      (A.val∩B.val).Nonempty → c A≠c B) :
    ∃ c : L → Fin 13,∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B := by
  classical
  let label : Vertex ≃ ↥(large L) := Fintype.equivOfCardEq (by simpa using eight.symm)
  let rows:=fun i : Vertex => (label i).val
  obtain ⟨s,a,h⟩:=realized_eight_graph (physicalBits rows)
  cases s with
  | six =>
    exact color_eight_with_six_clique L (a.equiv.trans label)
      (fun i j hi hj ne => six_of_shape h hi hj ne) minimum linear cover many cap support
  | matching => exact False.elim (noFive (transfer_five label (five_of_matching h)))
  | triangle => exact False.elim (noFive (transfer_five label (five_of_triangle h)))
  | four => exact False.elim (noFive (transfer_five label (five_of_four h)))
  | wheel =>
    have pair:=E19PairBudget.budget_23 L minimum linear cover many
    have sizes (b : Block) (hb : b∈large L) : 3≤b.card ∧ b.card≤5 :=
      ⟨(Finset.mem_filter.mp hb).2,cap _ (Finset.mem_filter.mp hb).1⟩
    have gross:=Erdos19.EightLines.eight_line_incidence_budget (large L) eight sizes pair
    have total : (∑ i : Vertex,(rows i).card)≤26 := by
      calc
        _ = ∑ A : ↥(large L),A.val.card := Equiv.sum_comp label _
        _ = ∑ b∈large L,b.card :=
          (Finset.sum_subtype (large L) (fun _ => Iff.rfl) Finset.card).symm
        _ ≤ 26 := gross
    have bound:=support_of_wheel h total
    change (unionOf (fun i => (label i).val)).card≤12 at bound
    rw [family_union label,support] at bound
    omega

end Erdos19.EightSearch
end

#print axioms Erdos19.EightSearch.color_eight_full_support
