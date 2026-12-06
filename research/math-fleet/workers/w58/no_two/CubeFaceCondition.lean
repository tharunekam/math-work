import NoTwoDegree

/-! Cube vertices and local face conditions used by both the saturation
and signed-adjacency arguments. No link-count hypothesis is needed here. -/
open SimpleGraph

namespace MathFleet.W58.SaturatedEmptyLink
open NoTwoDegree

abbrev Cube (n : ℕ) := Fin n → Bool

def FaceCondition {n : ℕ} (H : SimpleGraph (Cube n)) : Prop :=
  ∀ (x : Cube n) (i j : Fin n), i ≠ j → EmptySquareRungs.Allowed (face H x i j)

lemma face_comm {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i j : Fin n) :
    face H x i j = face H x j i := by
  unfold face
  omega

#print axioms face_comm

end MathFleet.W58.SaturatedEmptyLink
