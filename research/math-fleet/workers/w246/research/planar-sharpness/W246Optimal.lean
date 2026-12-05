import Family0
import Family1
import Family2
import W246Lower

namespace W246Deletions
open W126Planar

def Fits (p : Points) (hole : Fin 16) : Prop :=
  CoversHole p hole ∧ NoConvexSix p

private def chosen (h : Fin 16) : Points :=
  if h.val < 7 then points0 else if h.val = 7 then points1 else points2

private theorem allPins : (List.finRange 16).all (fun h => pinned (chosen h) h) = true := by
  decide +kernel

def InGrid (p : Points) (bound : Int) : Prop :=
  ∀ i : Fin 15, 0 ≤ (p i).1 ∧ (p i).1 ≤ bound ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ bound

private theorem smallCoordinates : InGrid points0 130 ∧ InGrid points1 130 ∧ InGrid points2 356 := by
  unfold InGrid
  decide +kernel

theorem exactlyThreeFamilies :
    (∃ p q r : Points, InGrid p 130 ∧ InGrid q 130 ∧ InGrid r 356 ∧
      ∀ h : Fin 16, Fits p h ∨ Fits q h ∨ Fits r h) ∧
    (∀ p q : Points, ¬ ∀ h : Fin 16, Fits p h ∨ Fits q h) := by
  constructor
  · refine ⟨points0, points1, points2, smallCoordinates.1, smallCoordinates.2.1, smallCoordinates.2.2, ?_⟩
    intro h
    have pinsOK := List.all_eq_true.mp allPins h (List.mem_finRange h)
    change pinned (chosen h) h = true at pinsOK
    unfold chosen at pinsOK
    split at pinsOK
    · exact Or.inl ⟨⟨realized0, pinsOK⟩, nonconvex0⟩
    · split at pinsOK
      · exact Or.inr (Or.inl ⟨⟨realized1, pinsOK⟩, nonconvex1⟩)
      · exact Or.inr (Or.inr ⟨⟨realized2, pinsOK⟩, nonconvex2⟩)
  · intro p q cover
    apply twoFamiliesCannotCover p q
    intro h
    exact (cover h).elim (fun a => Or.inl a.1) (fun b => Or.inr b.1)

#print axioms exactlyThreeFamilies
end W246Deletions
