import NoTwoDegree

/-! The opposite edges in a transverse direction give a predictor for the marked edge. -/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace MathFleet.W58.FaceDerivativePrediction

open MathFleet.W58.NoTwoDegree

/-- Whether the marked flag agrees with the difference of the other two flags. -/
def agrees (a b c : ℕ) : ℕ :=
  if a = (if b = c then 0 else 1) then 1 else 0

private lemma four_flags (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) :
    agrees a b c + agrees d b c + agrees b a d + agrees c a d +
      (if a+b+c+d = 4 then 4 else 0) =
      a+b+c+d + (if a+b+c+d = 0 then 4 else 0) := by
  have h₁ : a = 0 ∨ a = 1 := by omega
  have h₂ : b = 0 ∨ b = 1 := by omega
  have h₃ : c = 0 ∨ c = 1 := by omega
  have h₄ : d = 0 ∨ d = 1 := by omega
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> decide

noncomputable def correct {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (x : Fin n → Bool) (i j : Fin n) : ℕ :=
  agrees (edge H x i) (edge H x j) (edge H (flip x i) j)

/-- Count correct predictions on the four sides of one geometric square. -/
theorem face_count {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    correct H x i j + correct H (flip x j) i j +
      correct H x j i + correct H (flip x i) j i +
      (if face H x i j = 4 then 4 else 0) =
      face H x i j + (if face H x i j = 0 then 4 else 0) := by
  simp only [correct, face, edge_flip, edge_pair_flip H x hij,
    edge_pair_flip H x hij.symm]
  exact four_flags _ _ _ _ (edge_le_one H x i) (edge_le_one H x j)
    (edge_le_one H (flip x i) j) (edge_le_one H (flip x j) i)

private lemma sum_flip {n : ℕ} (f : (Fin n → Bool) → ℕ) (i : Fin n) :
    (∑ x, f (NoTwoDegree.flip x i)) = ∑ x, f x := by
  let e : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun x => NoTwoDegree.flip x i
      invFun := fun x => NoTwoDegree.flip x i
      left_inv := fun x => flip_twice x i
      right_inv := fun x => flip_twice x i }
  exact Equiv.sum_comp e f

/-- The unnormalized derivative prediction identity, before imposing square-freeness. -/
theorem pair_sum {n : ℕ} (H : SimpleGraph (Fin n → Bool)) {i j : Fin n} (hij : i ≠ j) :
    2 * (∑ x, (correct H x i j + correct H x j i)) +
      (∑ x, if face H x i j = 4 then 4 else 0) =
      ∑ x, (face H x i j + (if face H x i j = 0 then 4 else 0)) := by
  calc
    _ = ∑ x, (correct H x i j + correct H (flip x j) i j +
        correct H x j i + correct H (flip x i) j i +
        (if face H x i j = 4 then 4 else 0)) := by
      simp only [Finset.sum_add_distrib]
      rw [sum_flip (fun x => correct H x i j) j, sum_flip (fun x => correct H x j i) i]
      omega
    _ = _ := Finset.sum_congr rfl (fun x _ => face_count H x hij)

#print axioms face_count
#print axioms pair_sum

end MathFleet.W58.FaceDerivativePrediction
