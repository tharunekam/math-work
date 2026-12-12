import lemmas.FreeComponentF2f3.Assembly

/-!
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

-- Actual arithmetic objects. These checks also guard against replacing the
-- physical lists or charge predicate with freely supplied abstract parameters.
example : Nat → Finset Nat := FreeComponentF2f3.ordinarySet
example : Nat → List Nat := FreeComponentF2f3.ordinaryPrimes
example : Nat → List Nat := FreeComponentF2f3.roots
example : Nat → List Nat := FreeComponentF2f3.children
example : Nat → Nat → List Nat := FreeComponentF2f3.vertices
example : Nat → Nat → Prop := FreeComponentF2f3.Free

example (n C : Nat) :
    Free n C ↔ ∀ r ∈ n.primeFactors, r ≠ 2 → 2 ≤ n.factorization r →
      ¬ r ∣ C ∧ ∀ p ∈ vertices n C, ¬ r ∣ p + 1 := Iff.rfl

example (n C : Nat) :
    vertices n C = componentVertices (ordinaryPrimes n) C.primeFactorsList
      (fun p => (p + 1).primeFactorsList.filter (fun q => q != 2)) := rfl

example {n p : Nat} :
    p ∈ ordinaryPrimes n ↔
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
  FreeComponentF2f3.ordinaryPrimes_mem_iff

example (n : Nat) : (ordinaryPrimes n).Nodup :=
  FreeComponentF2f3.ordinaryPrimes_nodup n

example (n C : Nat) : vertices n C ⊆ ordinaryPrimes n :=
  FreeComponentF2f3.vertices_subset n C

example {n C p : Nat} (member : p ∈ vertices n C) :
    p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
  FreeComponentF2f3.vertices_ordinary member

example (n C : Nat) : (vertices n C).Nodup :=
  FreeComponentF2f3.vertices_nodup n C

example {n C p : Nat} (member : p ∈ vertices n C) : Nat.Prime p :=
  FreeComponentF2f3.vertices_prime member

example {n C p : Nat} (member : p ∈ vertices n C) : 0 < p :=
  FreeComponentF2f3.vertices_positive member

example {n C p : Nat} (member : p ∈ vertices n C) : Odd p :=
  FreeComponentF2f3.vertices_odd member

example {n q : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (ordinary : q ∈ ordinaryPrimes n) : (2 * n).factorization q = 1 :=
  FreeComponentF2f3.ordinary_twice_factorization perfect ordinary

example {n q : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (ordinary : q ∈ ordinaryPrimes n) :
    ∃ p ∈ n.primeFactors,
      (1 + p ^ n.factorization p).factorization q = 1 ∧
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r ↔ r = p) ∧
      ∀ r ∈ n.primeFactors, r ≠ p →
        (1 + r ^ n.factorization r).factorization q = 0 :=
  FreeComponentF2f3.ordinary_unique_supplier perfect ordinary

example {n p : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (primeFactor : p ∈ n.primeFactors) : p ^ n.factorization p + 1 ∣ 2 * n :=
  FreeComponentF2f3.numerator_dvd perfect primeFactor

example {n C : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (divisor : C ∣ 2 ^ n.factorization 2 + 1) : ¬ 2 ∣ C :=
  FreeComponentF2f3.roots_away_two perfect even divisor

example {n C : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (divisor : C ∣ 2 ^ n.factorization 2 + 1)
    (zeroCharge : Free n C) : roots C ⊆ ordinaryPrimes n :=
  FreeComponentF2f3.roots_mem perfect even divisor zeroCharge

example {n C : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (zeroCharge : Free n C) {p : Nat} (member : p ∈ vertices n C) :
    children p ⊆ ordinaryPrimes n :=
  FreeComponentF2f3.children_mem perfect zeroCharge member

example {C : Nat} (nonzero : C ≠ 0) : (roots C).prod = C :=
  FreeComponentF2f3.roots_prod nonzero

example (p : Nat) : p + 1 = 2 ^ successorBin p * (children p).prod :=
  FreeComponentF2f3.children_factorization p

example {n C p : Nat} (member : p ∈ vertices n C) : 0 < successorBin p :=
  FreeComponentF2f3.vertices_binary_positive member

example (p : Nat) : (children p).prod ∣ p + 1 :=
  FreeComponentF2f3.children_prod_dvd p

example {n C : Nat} (perfect : Erdos1052.IsUnitaryPerfect n) (even : 2 ∣ n) :
    (2 ^ n.factorization 2 + 1) * eulerNum (vertices n C) ∣ 2 * n :=
  FreeComponentF2f3.selected_numerators_dvd perfect even

example {n C : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (divisor : C ∣ 2 ^ n.factorization 2 + 1) :
    (roots C ++ (vertices n C).flatMap children).prod ∣ 2 * n :=
  FreeComponentF2f3.incidence_prod_dvd perfect even divisor

example {n C : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (divisor : C ∣ 2 ^ n.factorization 2 + 1)
    (zeroCharge : Free n C) :
    roots C ++ (vertices n C).flatMap children ⊆ ordinaryPrimes n :=
  FreeComponentF2f3.incidence_mem perfect even divisor zeroCharge

example {n C : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (divisor : C ∣ 2 ^ n.factorization 2 + 1)
    (zeroCharge : Free n C) :
    (roots C ++ (vertices n C).flatMap children).Nodup :=
  FreeComponentF2f3.incidence_nodup perfect even divisor zeroCharge

-- The ambient ratio bound uses the original unitary product and keeps 2 in
-- the complement. Its premises contain no ratio or forest invariant.
example {n : Nat} {S : List Nat} (unique : S.Nodup)
    (ordinary : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    (∏ p ∈ S.toFinset, p ^ n.factorization p) = S.prod :=
  FreeComponentF2f3.ordinary_list_ppart unique ordinary

example {n : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    {S : List Nat} (unique : S.Nodup)
    (ordinary : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    S.prod ∣ n :=
  FreeComponentF2f3.ordinary_list_prod_dvd perfect unique ordinary

example {n : Nat} (perfect : Erdos1052.IsUnitaryPerfect n) (even : 2 ∣ n)
    {S : List Nat} (unique : S.Nodup)
    (ordinary : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    eulerNum S < 2 * S.prod :=
  FreeComponentF2f3.ordinary_list_euler_cap perfect even unique ordinary

section ActualConstructor

variable {n C : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
  (even : 2 ∣ n) (divisor : C ∣ 2 ^ n.factorization 2 + 1)
  (zeroCharge : Free n C)

-- Data-valued contract: no abstract supplier permutation is a parameter.
example : OrdinaryForest successorBin (fun _ => 0) :=
  FreeComponentF2f3.actualForest perfect even divisor zeroCharge

example : (actualForest perfect even divisor zeroCharge).vertices = vertices n C :=
  FreeComponentF2f3.actualForest_vertices perfect even divisor zeroCharge

example : (actualForest perfect even divisor zeroCharge).roots = roots C :=
  FreeComponentF2f3.actualForest_roots perfect even divisor zeroCharge

example : (actualForest perfect even divisor zeroCharge).children = children :=
  FreeComponentF2f3.actualForest_children perfect even divisor zeroCharge

example : (actualForest perfect even divisor zeroCharge).vertices.Nodup :=
  FreeComponentF2f3.actualForest_nodup perfect even divisor zeroCharge

example : (actualForest perfect even divisor zeroCharge).roots.prod = C :=
  FreeComponentF2f3.actualForest_roots_prod perfect even divisor zeroCharge

example : (actualForest perfect even divisor zeroCharge).vertices.prod ∣ n :=
  FreeComponentF2f3.actualForest_prod_dvd perfect even divisor zeroCharge

example : eulerNum (actualForest perfect even divisor zeroCharge).vertices <
    2 * (actualForest perfect even divisor zeroCharge).vertices.prod :=
  FreeComponentF2f3.actualForest_euler_cap perfect even divisor zeroCharge

example : ∃ F : OrdinaryForest successorBin (fun _ => 0),
    F.vertices = vertices n C ∧ F.roots = C.primeFactorsList ∧ F.children = children ∧
    F.vertices.Nodup ∧ F.roots.prod = C ∧ F.vertices.prod ∣ n ∧
    eulerNum F.vertices < 2 * F.vertices.prod :=
  FreeComponentF2f3.actual_free_component perfect even divisor zeroCharge

end ActualConstructor
