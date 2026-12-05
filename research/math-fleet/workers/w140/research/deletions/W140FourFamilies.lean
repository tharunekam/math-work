import Family0
import Family1
import Family2
import Family3
import W140DeletionCover

/-! Sharpness across sixteen deletions of the seven W140 signed triples. -/

namespace W140Deletions
open W126Planar

theorem exactlyFourFamilies :
    (∃ p q r s : Points, ∀ h : Fin 16, Fits p h ∨ Fits q h ∨ Fits r h ∨ Fits s h) ∧
    (∀ p q r : Points, ¬ ∀ h : Fin 16, Fits p h ∨ Fits q h ∨ Fits r h) :=
  exactlyFourOfRealizations ⟨realized0, nonconvex0⟩ ⟨realized1, nonconvex1⟩
    ⟨realized2, nonconvex2⟩ ⟨realized3, nonconvex3⟩

#print axioms exactlyFourFamilies
end W140Deletions
