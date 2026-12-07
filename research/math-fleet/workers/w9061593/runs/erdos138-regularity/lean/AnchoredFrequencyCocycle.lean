import AnchoredFrequencyPredictor

namespace E138Regularity.Higher
open Classical

private theorem frequency_cons_rebuild {G : Type*} {m : ℕ} (t : Fin (m+1) → G) :
    Fin.cons (t 0) (Fin.tail t)=t := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem frequency_cube_cons_value {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {m : ℕ} (φ : (Fin (m+1) → G) → H) (x a : G) (r h : Fin m → G) :
    frequencyCubeValue (m+1) φ (Fin.cons x r) (Fin.cons a h) =
      frequencyCubeValue m (fun t => φ (Fin.cons (x+a) t)) r h -
      frequencyCubeValue m (fun t => φ (Fin.cons x t)) r h := by
  simp only [frequencyCubeValue,frequencyCubeAlternate,frequencyCubePoint,Fin.cons_zero,Fin.tail_cons,
    if_true,Bool.false_eq_true,if_false,add_zero]

/-- The full mixed frequency difference obeys an exact cocycle identity
in each side coordinate, with the second contribution taken at the
translated origin. -/
theorem mixed_frequency_cocycle {G H : Type*} [AddCommGroup G] [AddCommGroup H] (m : ℕ)
    (φ : (Fin m → G) → H) (r h : Fin m → G) (i : Fin m) (a b : G) :
    frequencyCubeValue m φ r (Function.update h i (a+b)) =
      frequencyCubeValue m φ r (Function.update h i a) +
      frequencyCubeValue m φ (Function.update r i (r i+a)) (Function.update h i b) := by
  induction m generalizing a b with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    let Coc (r h : Fin (m+1) → G) := frequencyCubeValue (m+1) φ r (Function.update h i (a+b)) =
      frequencyCubeValue (m+1) φ r (Function.update h i a) +
      frequencyCubeValue (m+1) φ (Function.update r i (r i+a)) (Function.update h i b)
    have head (x v : G) (t z : Fin m → G) : Coc (Fin.cons x t) (Fin.cons v z) := by
      dsimp only [Coc]
      cases i using Fin.cases with
      | zero =>
        simp only [frequency_cons_zero,Fin.cons_zero,frequency_cube_cons_value,add_assoc]
        abel
      | succ j =>
        simp only [frequency_cons_succ,Fin.cons_succ,frequency_cube_cons_value]
        rw [ih (fun t => φ (Fin.cons (x+v) t)) t z j a b,
          ih (fun t => φ (Fin.cons x t)) t z j a b]
        abel
    have q := head (r 0) (h 0) (Fin.tail r) (Fin.tail h)
    simpa only [frequency_cons_rebuild,Coc] using q

/-- A stable translated anchor removes the cocycle displacement and gives
a genuine additive relation among the three predicted side frequencies. -/
theorem anchored_frequency_side_additive {G H : Type*} [AddCommGroup G] [AddCommGroup H] (m : ℕ)
    (φ : (Fin m → G) → H) (s h : Fin m → G) (i : Fin m) (a b : G)
    (stable : frequencyCubeValue m φ (Function.update s i (s i+a)) (Function.update h i b) =
      frequencyCubeValue m φ s (Function.update h i b)) :
    frequencyCubeValue m φ s (Function.update h i (a+b)) =
      frequencyCubeValue m φ s (Function.update h i a)+frequencyCubeValue m φ s (Function.update h i b) := by
  rw [mixed_frequency_cocycle m φ s h i a b,stable]

end E138Regularity.Higher
