import W868Draft.EndpointQuotient
import W868Draft.NonfoldData

namespace W868.SmallestNonfold

open SimpleGraph Erdos595Research.EndpointQuotient
open Data (adjacency endpoints face)

/-- The 22 prescribed triangles on 29 edge labels. -/
def Triangle (a b c : Fin 29) : Prop := Data.Triangle a b c

private def host : SimpleGraph (Fin 11) where
  Adj x y := adjacency x y = true
  symm := ⟨fun x y h => (Data.adjacency_symm y x).trans h⟩
  loopless := ⟨by
    intro x h
    rw [Data.adjacency_diag] at h
    cases h⟩

private theorem free : host.CliqueFree 4 := by
  by_contra h
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp h
  have edge (i j : Fin 4) (hne : i ≠ j) : host.Adj (f i) (f j) := f.toHom.map_adj hne
  exact Data.noFour _ _ _ _ (edge 0 1 (by decide)) (edge 0 2 (by decide))
    (edge 0 3 (by decide)) (edge 1 2 (by decide)) (edge 1 3 (by decide)) (edge 2 3 (by decide))

theorem realized : Realizable Triangle := by
  let label (i : Fin 29) : host.edgeSet :=
    ⟨s((endpoints i).1,(endpoints i).2), Data.listedEdges i⟩
  refine ⟨11, host, free, label, ?_⟩
  rintro a b c ⟨i, hi⟩
  have ha : (face i).1 = a := congrArg Prod.fst hi
  have hb : (face i).2.1 = b := congrArg (fun t => t.2.1) hi
  have hc : (face i).2.2 = c := congrArg (fun t => t.2.2) hi
  subst a
  subst b
  subst c
  obtain ⟨ab, ca, bc⟩ := Data.triangleIncidences i
  refine ⟨(endpoints (face i).1).1, (endpoints (face i).1).2,
    (endpoints (face i).2.1).2, rfl, ?_, ?_⟩
  · change s(_,_) = s(_,_)
    rw [ab]
  · change s(_,_) = s(_,_)
    rw [ca, bc]
    exact Sym2.eq_swap

theorem does_not_fold :
    ¬ ∃ f : Fin 29 → Fin 3, ∀ a b c, Triangle a b c →
      f a ≠ f b ∧ f b ≠ f c ∧ f c ≠ f a :=
  Data.noThreeColoring

end W868.SmallestNonfold

#print axioms W868.SmallestNonfold.realized
#print axioms W868.SmallestNonfold.does_not_fold
