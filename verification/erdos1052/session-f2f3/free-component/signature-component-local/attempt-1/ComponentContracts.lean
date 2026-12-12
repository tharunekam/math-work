import lemmas.FreeComponentF2f3.Component

/-
Independent explicit interface contracts for the actual free-component packet.
Author/reviewer: sess-20261211-2242-f2f3, audit_prs.
These declarations state the intended types directly. They do not reflect inferred
source types, synthesize them with type_of%, or reproduce any source proof body.
The ambient predicate, exact old forest type, and actual divisibility assumptions
remain visible. This file is a final-gate input, not a Lean acceptance receipt.
-/

noncomputable section

open Erdos1052.SplitForestDyadic
open FreeComponentF2f3
open scoped BigOperators

-- The finite reachability component: six structural facts and its constructor.
example : List Nat → List Nat → (Nat → List Nat) → List Nat :=
  FreeComponentF2f3.componentVertices

example {P R : List Nat} {ch : Nat → List Nat} {q : Nat} :
    q ∈ componentVertices P R ch ↔ q ∈ P ∧ Reached P R ch q :=
  FreeComponentF2f3.componentVertices_mem

example (P R : List Nat) (ch : Nat → List Nat) :
    componentVertices P R ch ⊆ P :=
  FreeComponentF2f3.componentVertices_subset P R ch

example {P R : List Nat} {ch : Nat → List Nat}
    (rootClosure : R ⊆ P)
    (edgeClosure : ∀ p ∈ componentVertices P R ch, ∀ q ∈ ch p, q ∈ P)
    {q : Nat} (reachable : Reached P R ch q) : q ∈ P :=
  FreeComponentF2f3.component_reached_mem rootClosure edgeClosure reachable

example {P R : List Nat} {ch : Nat → List Nat}
    (rootClosure : R ⊆ P)
    (edgeClosure : ∀ p ∈ componentVertices P R ch, ∀ q ∈ ch p, q ∈ P)
    {q : Nat} : q ∈ componentVertices P R ch ↔ Reached P R ch q :=
  FreeComponentF2f3.componentVertices_mem_iff rootClosure edgeClosure

example {P : List Nat} (R : List Nat) (ch : Nat → List Nat)
    (unique : P.Nodup) : (componentVertices P R ch).Nodup :=
  FreeComponentF2f3.componentVertices_nodup R ch unique

example {P R : List Nat} {ch : Nat → List Nat}
    (unique : P.Nodup) (rootClosure : R ⊆ P)
    (edgeClosure : ∀ p ∈ componentVertices P R ch, ∀ q ∈ ch p, q ∈ P)
    (uniqueIncidences : (R ++ (componentVertices P R ch).flatMap ch).Nodup) :
    (componentVertices P R ch).Perm (R ++ (componentVertices P R ch).flatMap ch) :=
  FreeComponentF2f3.component_supplied unique rootClosure edgeClosure uniqueIncidences

section AbstractConstructor

variable (bin : Nat → Nat) (P R : List Nat) (ch : Nat → List Nat)
  (unique : P.Nodup) (rootClosure : R ⊆ P)
  (edgeClosure : ∀ p ∈ componentVertices P R ch, ∀ q ∈ ch p, q ∈ P)
  (uniqueIncidences : (R ++ (componentVertices P R ch).flatMap ch).Nodup)
  (successorFactors : ∀ p ∈ componentVertices P R ch,
    p + 1 = 2 ^ bin p * (ch p).prod)
  (positive : ∀ p ∈ componentVertices P R ch, 0 < p)
  (binaryPositive : ∀ p ∈ componentVertices P R ch, 0 < bin p)

-- Data-valued contract: the original OrdinaryForest with exactly zero odd charge.
example : OrdinaryForest bin (fun _ => 0) :=
  FreeComponentF2f3.component bin P R ch unique rootClosure edgeClosure
    uniqueIncidences successorFactors positive binaryPositive

example :
    (component bin P R ch unique rootClosure edgeClosure uniqueIncidences
      successorFactors positive binaryPositive).vertices = componentVertices P R ch :=
  FreeComponentF2f3.component_vertices bin P R ch unique rootClosure edgeClosure
    uniqueIncidences successorFactors positive binaryPositive

example :
    (component bin P R ch unique rootClosure edgeClosure uniqueIncidences
      successorFactors positive binaryPositive).roots = R :=
  FreeComponentF2f3.component_roots bin P R ch unique rootClosure edgeClosure
    uniqueIncidences successorFactors positive binaryPositive

example :
    (component bin P R ch unique rootClosure edgeClosure uniqueIncidences
      successorFactors positive binaryPositive).children = ch :=
  FreeComponentF2f3.component_children bin P R ch unique rootClosure edgeClosure
    uniqueIncidences successorFactors positive binaryPositive

example :
    (component bin P R ch unique rootClosure edgeClosure uniqueIncidences
      successorFactors positive binaryPositive).vertices ⊆ P :=
  FreeComponentF2f3.component_subset bin P R ch unique rootClosure edgeClosure
    uniqueIncidences successorFactors positive binaryPositive

example :
    (component bin P R ch unique rootClosure edgeClosure uniqueIncidences
      successorFactors positive binaryPositive).vertices.Nodup :=
  FreeComponentF2f3.component_nodup bin P R ch unique rootClosure edgeClosure
    uniqueIncidences successorFactors positive binaryPositive

example {q : Nat} :
    q ∈ (component bin P R ch unique rootClosure edgeClosure uniqueIncidences
      successorFactors positive binaryPositive).vertices ↔ Reached P R ch q :=
  FreeComponentF2f3.component_mem_iff bin P R ch unique rootClosure edgeClosure
    uniqueIncidences successorFactors positive binaryPositive

example {q : Nat} (root : q ∈ R) :
    q ∈ (component bin P R ch unique rootClosure edgeClosure uniqueIncidences
      successorFactors positive binaryPositive).vertices :=
  FreeComponentF2f3.component_root_mem bin P R ch unique rootClosure edgeClosure
    uniqueIncidences successorFactors positive binaryPositive root

example :
    (component bin P R ch unique rootClosure edgeClosure uniqueIncidences
      successorFactors positive binaryPositive).roots.prod = R.prod :=
  FreeComponentF2f3.component_roots_prod bin P R ch unique rootClosure edgeClosure
    uniqueIncidences successorFactors positive binaryPositive

end AbstractConstructor

