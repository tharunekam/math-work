prelude
import W868Draft.NonfoldCoverSeven
import W868Draft.CoverThresholdHost

namespace W868.CoverThreshold
open W868.SmallestNonfold.Data

/-- The same 29-label example attains seven cover vertices. -/
theorem nonfolding_with_seven : ∃ H : Host (Fin 11) Triangle, H.Cover 7 ∧ ¬ Folds Triangle := by
  let H : Host (Fin 11) Triangle := {
    adj := fun x y => adjacency x y = true
    symm := fun x y h => (adjacency_symm y x).trans h
    irr := fun x h => Bool.false_ne_true ((adjacency_diag x).symm.trans h)
    noFour := noFour
    endpoints := endpoints
    present := listedEdges
    realizes := by
      rintro a b c ⟨i,hi⟩
      have ha : (face i).1=a := congrArg Prod.fst hi
      have hb : (face i).2.1=b := congrArg (fun t => t.2.1) hi
      have hc : (face i).2.2=c := congrArg (fun t => t.2.2) hi
      subst a; subst b; subst c
      obtain ⟨ab,ca,bc⟩ := triangleIncidences i
      refine ⟨(endpoints (face i).1).1,(endpoints (face i).1).2,(endpoints (face i).2.1).2,
        Or.inl rfl,Or.inl ?_,Or.inr ?_⟩
      · exact Prod.ext ab rfl
      · exact Prod.ext ca bc }
  refine ⟨H, ⟨sevenCover, @sevenCover_unique, ?_⟩, noThreeColoring⟩
  intro x y hx hy h
  exact Bool.false_ne_true ((sevenCover_covers x y hx hy).symm.trans h)

end W868.CoverThreshold

#print axioms W868.CoverThreshold.nonfolding_with_seven
