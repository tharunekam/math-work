import FiveConcurrentRows
import ProjectiveFourRows

namespace FourPointLines.ProjectiveFiveRows
open Lean.Grind FourPointLines.ProjectiveChart FourPointLines.ProjectiveFourRows

def mark [CommRing K] (L C : Fin 5 → Triple K) (j i : Fin 5) : Triple K :=
  cross (L j) (C i)

def consecutive (a b c : Fin 5) : Prop :=
  (b.val = a.val+1 ∧ c.val = b.val+1) ∨
    (b.val = c.val+1 ∧ a.val = b.val+1)

instance (a b c : Fin 5) : Decidable (consecutive a b c) := by
  unfold consecutive
  infer_instance

structure SquareGrid [CommRing K] (L C : Fin 5 → Triple K) : Prop where
  separateOnColumn : ∀ i k j, i ≠ k → cross (mark L C i j) (mark L C k j) ≠ origin
  separateOnRow : ∀ i j k, j ≠ k → cross (mark L C i j) (mark L C i k) ≠ origin
  diagonals : ∀ a b c i j k, consecutive a b c → consecutive i j k →
    determinant (mark L C a i) (mark L C b j) (mark L C c k) = 0

private theorem rotate_zero [CommRing K] (a b c : Triple K)
    (h : determinant a b c = 0) : determinant b c a = 0 := by
  dsimp [determinant, evaluate, cross] at h ⊢
  grind

private theorem reverse_zero [CommRing K] (a b c : Triple K)
    (h : determinant a b c = 0) : determinant c b a = 0 := by
  dsimp [determinant, evaluate, cross] at h ⊢
  grind

private theorem row_meet_nonzero [CommRing K] {L C : Fin 5 → Triple K}
    (g : SquareGrid L C) (i k : Fin 5) (hik : i ≠ k) : cross (L i) (L k) ≠ origin := by
  have sep := g.separateOnColumn i k 0 hik
  have not_on := mark_off_other_row (L i) (L k) (C 0) sep
  intro he
  apply not_on
  have cyclic : evaluate (L i) (cross (L k) (C 0)) =
      evaluate (C 0) (cross (L i) (L k)) := by dsimp [evaluate, cross]; grind
  rw [cyclic, he]
  dsimp [evaluate, origin]
  grind

private theorem four_row_window [Field K] {L C : Fin 5 → Triple K}
    (g : SquareGrid L C) (w : Fin 4 → Fin 5) (inj : ∀ i k, w i = w k → i=k)
    (first : consecutive (w 0) (w 1) (w 2))
    (second : consecutive (w 1) (w 2) (w 3)) :
    FourRowPattern (fun i => L (w i)) C := by
  constructor
  · intro i k j hik
    exact g.separateOnColumn (w i) (w k) j (fun he => hik (inj _ _ he))
  · intro i j k hjk
    exact g.separateOnRow (w i) j k hjk
  · intro i j k hj hk
    have forward : consecutive i j k := Or.inl ⟨hj,hk⟩
    have backward : consecutive k j i := Or.inr ⟨hj,hk⟩
    exact ⟨g.diagonals _ _ _ _ _ _ second forward, g.diagonals _ _ _ _ _ _ second backward,
      rotate_zero _ _ _ (g.diagonals _ _ _ _ _ _ first forward),
      rotate_zero _ _ _ (g.diagonals _ _ _ _ _ _ first backward)⟩

private def backwards (i : Fin 4) : Fin 5 := ⟨3-i.val, by omega⟩
private def firstFour (i : Fin 4) : Fin 5 := ⟨i.val, by omega⟩
private def lastFour (i : Fin 4) : Fin 5 := ⟨i.val+1, by omega⟩

/-- Five projective row lines in a five-by-five grid with distinct marks on
each row and column and collinear length-three diagonals have a common point. -/
theorem rows_concur [Field K] (L C : Fin 5 → Triple K) (g : SquareGrid L C) :
    ∃ p : Triple K, p ≠ origin ∧ ∀ j : Fin 5, evaluate (L j) p = 0 := by
  have dep (w : Fin 4 → Fin 5) (inj : ∀ i k, w i = w k → i=k)
      (a : consecutive (w 0) (w 1) (w 2)) (b : consecutive (w 1) (w 2) (w 3)) :
      determinant (L (w 1)) (L (w 2)) (L (w 3)) = 0 :=
    middle_triple_dependent (L := fun i => L (w i)) (C := C) (four_row_window g w inj a b)
  have h210 := dep backwards (by decide) (by decide) (by decide)
  have h123 := dep firstFour (by decide) (by decide) (by decide)
  have h234 := dep lastFour (by decide) (by decide) (by decide)
  obtain ⟨p,hp,h₀,h₁,h₂,h₃,h₄⟩ := five_rows_concurrent (L 0) (L 1) (L 2) (L 3) (L 4)
    (row_meet_nonzero g 1 2 (by decide)) (row_meet_nonzero g 2 3 (by decide))
    (reverse_zero (L 2) (L 1) (L 0) h210) h123 h234
  refine ⟨p,hp,fun j => ?_⟩
  have split : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases split j with h | h | h | h | h <;> subst j <;> assumption

end FourPointLines.ProjectiveFiveRows
