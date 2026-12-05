import Points0
import Points1
import Points2
import Points3
import W140DeletionLower

/-! The least number of fifteen-point configurations for W140's sixteen signed deletion cases. -/

namespace W140Deletions
open W126Planar

def Fits (p : Points) (h : Fin 16) : Prop := CoversHole p h ∧ NoConvexSix p

private def chosen (h : Fin 16) : Points :=
  if h.val < 7 then points0 else if h.val < 9 then points1
  else if h.val < 14 then points2 else points3

private theorem allPins : (List.finRange 16).all (fun h => pinned (chosen h) h) = true := by
  decide +kernel

theorem exactlyFourOfRealizations
    (w0 : Realizes points0 ∧ NoConvexSix points0) (w1 : Realizes points1 ∧ NoConvexSix points1)
    (w2 : Realizes points2 ∧ NoConvexSix points2) (w3 : Realizes points3 ∧ NoConvexSix points3) :
    (∃ p q r s : Points, ∀ h : Fin 16, Fits p h ∨ Fits q h ∨ Fits r h ∨ Fits s h) ∧
    (∀ p q r : Points, ¬ ∀ h : Fin 16, Fits p h ∨ Fits q h ∨ Fits r h) := by
  constructor
  · refine ⟨points0, points1, points2, points3, ?_⟩
    intro hole
    have hp := List.all_eq_true.mp allPins hole (List.mem_finRange hole)
    change pinned (chosen hole) hole = true at hp
    unfold chosen at hp
    split at hp
    · exact Or.inl ⟨⟨w0.1, hp⟩, w0.2⟩
    · split at hp
      · exact Or.inr (Or.inl ⟨⟨w1.1, hp⟩, w1.2⟩)
      · split at hp
        · exact Or.inr (Or.inr (Or.inl ⟨⟨w2.1, hp⟩, w2.2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨w3.1, hp⟩, w3.2⟩))
  · intro p q r cover
    apply threeFamiliesCannotCover p q r
    intro h
    rcases cover h with hp | hq | hr
    · exact Or.inl hp.1
    · exact Or.inr (Or.inl hq.1)
    · exact Or.inr (Or.inr hr.1)

end W140Deletions
