import C4OrientedBudget

/-! Literal graph signatures and named axiom reports for the two-orientation budget. -/

open SimpleGraph Erdos159Research

example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} {d : G.Dart} :
    d ∈ edgeOrientationFinset G F ↔ d.edge ∈ F :=
  mem_edgeOrientationFinset G

example {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ F) :
    (edgeOrientationFinset G F).filter (fun d => d.edge = e) =
      Finset.univ.filter (fun d : G.Dart => d.edge = e) :=
  edgeOrientationFinset_fiber G he

example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    (edgeOrientationFinset G F).card = 2 * F.card :=
  edgeOrientationFinset_card G hF

example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (D : Finset G.Dart)
    (havoid : ∀ d ∈ D, d.edge ∉ F) :
    2 * F.card + D.card ≤ 2 * G.edgeFinset.card :=
  excluded_edges_dart_budget G hF D havoid

example {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (P : Finset (V × V))
    (hP : ∀ p ∈ P, G.Adj p.1 p.2)
    (havoid : ∀ p ∈ P, s(p.1, p.2) ∉ F) :
    2 * F.card + P.card ≤ 2 * G.edgeFinset.card :=
  excluded_edges_ordered_pair_budget G hF P hP havoid

#print axioms Erdos159Research.mem_edgeOrientationFinset
#print axioms Erdos159Research.edgeOrientationFinset_fiber
#print axioms Erdos159Research.edgeOrientationFinset_card
#print axioms Erdos159Research.excluded_edges_dart_budget
#print axioms Erdos159Research.excluded_edges_ordered_pair_budget
