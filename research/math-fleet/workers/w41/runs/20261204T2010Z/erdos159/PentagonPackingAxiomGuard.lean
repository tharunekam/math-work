import C4PentagonPacking

/-! Literal statements and axiom audit for maximal disjoint pentagon packings. -/

open Finset SimpleGraph Erdos159Research
universe u
variable {V : Type u}

example (G : SimpleGraph V) (S : Finset V) :
    ∃ P : List (Copy (cycleGraph 5) G), ∃ R : Finset V,
      P.Pairwise (fun f g => ∀ i j, f i ≠ g j) ∧
      (∀ f ∈ P, ∀ i, f i ∈ S) ∧
      (∀ x, x ∈ R ↔ x ∈ S ∧ ∀ f ∈ P, ∀ i, f i ≠ x) ∧
      S.card = R.card + 5 * P.length ∧
      ¬ (cycleGraph 5).IsContained (G.induce (R : Set V)) :=
  exists_maximal_pentagon_packing G S

example [Fintype V] (G : SimpleGraph V) (h4 : ¬ (cycleGraph 4).IsContained G) :
    ∃ P : List (Copy (cycleGraph 5) G), ∃ R : Finset V,
      P.Pairwise (fun f g => ∀ i j, f i ≠ g j) ∧
      (∀ x, x ∈ R ↔ ∀ f ∈ P, ∀ i, f i ≠ x) ∧
      ¬ (cycleGraph 5).IsContained (G.induce (R : Set V)) ∧
      R.card ≤ G.indepNum * (Nat.sqrt (2*G.indepNum-1) + 2) ∧
      Fintype.card V = 5 * P.length + R.card := exists_pentagon_packing_with_small_remainder G h4

#print axioms Erdos159Research.exists_maximal_pentagon_packing
#print axioms Erdos159Research.exists_pentagon_packing_with_small_remainder
