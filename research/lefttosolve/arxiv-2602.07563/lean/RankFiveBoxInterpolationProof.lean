import RankFiveBoxInterpolationGrid

noncomputable section
open Polynomial
open scoped Polynomial

namespace WastlundRankFiveBoxInterpolation

theorem real_identity (m n z : ℂ) : difference m n z = 0 := by
  have base (i : Fin 16) (j : Fin 21) (k : Fin 16) :
      difference (i.val : ℂ) (j.val : ℂ) (k.val : ℂ) = 0 := by
    have e := congrArg (Int.castRingHom ℂ) (grid_zero i j k)
    rw [map_difference] at e
    simpa using e
  have row (t : ℂ) (j : Fin 21) (k : Fin 16) :
      difference t (j.val : ℂ) (k.val : ℂ) = 0 := by
    let p : ℂ[X] := difference X (C (j.val : ℂ)) (C (k.val : ℂ))
    have e (v : ℂ) : p.eval v = difference v (j.val : ℂ) (k.val : ℂ) := by
      change (evalRingHom v) (difference X _ _) = _
      rw [map_difference]
      simp
    rw [← e]
    apply zero_by_grid 15 p (degree_m 0 _ _)
    intro i
    rw [e]
    exact base i j k
  have sheet (t s : ℂ) (k : Fin 16) : difference t s (k.val : ℂ) = 0 := by
    let p : ℂ[X] := difference (C t) X (C (k.val : ℂ))
    have e (v : ℂ) : p.eval v = difference t v (k.val : ℂ) := by
      change (evalRingHom v) (difference _ X _) = _
      rw [map_difference]
      simp
    rw [← e]
    apply zero_by_grid 20 p (degree_n _ 0 _)
    intro j
    rw [e]
    exact row t j k
  let p : ℂ[X] := difference (C m) (C n) X
  have e (v : ℂ) : p.eval v = difference m n v := by
    change (evalRingHom v) (difference _ _ X) = _
    rw [map_difference]
    simp
  rw [← e]
  apply zero_by_grid 15 p (degree_z _ _ 0)
  intro k
  rw [e]
  exact sheet m n k

end WastlundRankFiveBoxInterpolation
