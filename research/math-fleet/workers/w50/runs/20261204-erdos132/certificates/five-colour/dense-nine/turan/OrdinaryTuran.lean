import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.NormNum

namespace Erdos132.OrdinaryTuran
open SimpleGraph

/-- Six marked pairs leave at least thirty ordinary edges. -/
theorem dense_of_six_marks (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (few : Gᶜ.edgeFinset.card≤6) : 30≤G.edgeFinset.card := by
  classical
  have dis : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  have eq := Finset.card_union_of_disjoint dis
  have top : (⊤ : SimpleGraph (Fin 9)).edgeFinset.card=36 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    decide
  rw [←SimpleGraph.edgeFinset_sup,sup_compl_eq_top,top] at eq
  omega

/-- At least thirty ordinary edges on nine sites force an ordinary four-clique. -/
theorem contains_four (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (dense : 30≤G.edgeFinset.card) : ¬G.CliqueFree 4 := by
  intro free
  have upper := SimpleGraph.CliqueFree.card_edgeFinset_le (r:=3) free
  have bound : G.edgeFinset.card≤27 := by simpa only [Fintype.card_fin] using upper
  omega

/-- With no ordinary five-clique, the same thirty edges force equality in
Turán's theorem. Equal residues after relabelling are exactly the nonedges. -/
theorem exact_four_chart (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (dense : 30≤G.edgeFinset.card) (free : G.CliqueFree 5) :
    ∃ p : Equiv.Perm (Fin 9), ∀ i j : Fin 9,
       G.Adj (p i) (p j) ↔ i.val%4≠j.val%4 := by
  have extremal : G.IsTuranMaximal 4 := by
    refine ⟨free,?_⟩
    intro H inst h
    have upper := SimpleGraph.CliqueFree.card_edgeFinset_le (r:=4) h
    have bound : H.edgeFinset.card≤30 := by simpa only [Fintype.card_fin] using upper
    exact bound.trans dense
  have iso : Nonempty (G ≃g turanGraph 9 4) := by
    simpa only [Fintype.card_fin] using extremal.nonempty_iso_turanGraph
  obtain ⟨e⟩ := iso
  refine ⟨e.symm.toEquiv,fun i j => ?_⟩
  exact e.symm.map_adj_iff

def markedPairs : List (Fin 9 × Fin 9) := [(0,4),(0,8),(4,8),(1,5),(2,6),(3,7)]

private theorem residue_pairs : ∀ i j : Fin 9, i<j →
    (i.val%4=j.val%4 ↔ (i,j)∈markedPairs) := by decide +kernel

/-- Either an ordinary five-site seed exists, or a permutation identifies all
six marked pairs with one triangle and three disjoint edges. -/
theorem five_or_triangle_matching (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (dense : 30≤G.edgeFinset.card) :
    ¬G.CliqueFree 5 ∨ ∃ p : Equiv.Perm (Fin 9), ∀ i j : Fin 9, i<j →
      (¬G.Adj (p i) (p j) ↔ (i,j)∈markedPairs) := by
  classical
  by_cases free : G.CliqueFree 5
  · obtain ⟨p,h⟩ := exact_four_chart G dense free
    right
    refine ⟨p,fun i j ij => ?_⟩
    rw [h,not_not]
    exact residue_pairs i j ij
  · exact Or.inl free

end Erdos132.OrdinaryTuran
#print axioms Erdos132.OrdinaryTuran.contains_four
#print axioms Erdos132.OrdinaryTuran.exact_four_chart
#print axioms Erdos132.OrdinaryTuran.five_or_triangle_matching
