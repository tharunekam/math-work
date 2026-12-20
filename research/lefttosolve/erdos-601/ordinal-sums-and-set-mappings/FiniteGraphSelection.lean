import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import FiniteSimultaneousRectangles

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Full independent subsets and full empty rectangles between pairs suffice
to select one independent set of full size in every member of a finite family. -/
theorem full_independent_selection_from_rectangles {I V : Type} [Fintype I]
    (G : SimpleGraph V) (D : I → Set V)
    (dis : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (inf : ∀ i, ℵ₀ ≤ #(D i))
    (rectangle : ∀ A B : Set V, Disjoint A B → ℵ₀ ≤ #A → ℵ₀ ≤ #B →
      ∃ S T : Set V, #A ≤ #S ∧ #B ≤ #T ∧ S ⊆ A ∧ T ⊆ B ∧ SeparatedColumns G.Adj (fun x => x ∈ S) (fun x => x ∈ T))
    (insideSet : ∀ A : Set V, ℵ₀ ≤ #A → ∃ B : Set V, #A ≤ #B ∧ B ⊆ A ∧ G.IsIndepSet B) :
    ∃ P : Set V, G.IsIndepSet P ∧ ∀ i, #(D i) ≤ #(P ∩ D i : Set V) := by
  classical
  let large (i : I) (S : V → Prop) := {x | S x} ⊆ D i ∧ #(D i) ≤ #({x | S x} : Set V)
  let ps : Finset (I × I) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have mem (i j : I) : (i,j) ∈ ps.toList ↔ i ≠ j := by simp [ps]
  have pair : ∀ i j, i ≠ j → ∀ A B, large i A → large j B →
      ∃ A' B', large i A' ∧ large j B' ∧
        (∀ x, A' x → A x) ∧ (∀ y, B' y → B y) ∧ SeparatedColumns G.Adj A' B' := by
    intro i j ne A B ha hb
    have d : Disjoint {x | A x} {x | B x} := (dis i j ne).mono ha.1 hb.1
    obtain ⟨S,T,s,t,sa,tb,apart⟩ := rectangle {x | A x} {x | B x} d
      ((inf i).trans ha.2) ((inf j).trans hb.2)
    exact ⟨(fun x => x ∈ S),(fun x => x ∈ T),⟨sa.trans ha.1,ha.2.trans s⟩,⟨tb.trans hb.1,hb.2.trans t⟩,
      fun _ h => sa h, fun _ h => tb h,apart⟩
  obtain ⟨E, big, _, cross⟩ := finite_simultaneous_rectangles large G.Adj pair ps.toList
    (fun p h => (mem p.1 p.2).mp h) (fun i x => x ∈ D i) (fun _ => ⟨Set.Subset.rfl, le_rfl⟩)
  have inside (i : I) := insideSet {x | E i x} ((inf i).trans (big i).2)
  choose S size sub indep using inside
  refine ⟨⋃ i, S i, (isIndepSet_iff G).2 ?_, ?_⟩
  · intro x hx y hy ne
    obtain ⟨i,xi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,yj⟩ := Set.mem_iUnion.mp hy
    by_cases ij : i = j
    · subst j
      exact (isIndepSet_iff G).mp (indep i) xi yj ne
    · exact cross (i,j) ((mem i j).mpr ij) x (sub i xi) y (sub j yj)
  · intro i
    apply ((big i).2.trans (size i)).trans
    apply Cardinal.mk_le_mk_of_subset
    exact fun x hx => ⟨Set.mem_iUnion.mpr ⟨i,hx⟩, (big i).1 (sub i hx)⟩

end OrdinalRay

#print axioms OrdinalRay.full_independent_selection_from_rectangles
