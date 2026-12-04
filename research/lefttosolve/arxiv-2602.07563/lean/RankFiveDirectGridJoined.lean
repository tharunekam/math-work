import RankFiveDirectRows0
import RankFiveDirectRows4
import RankFiveDirectRows8
import RankFiveDirectRows12
namespace WastlundRankFiveDirect
open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic
theorem checked : ∀ (i : Fin 16) (j : Fin 21) (k : Fin 16),
    let m := (i.val : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY i.val j.val r.val) := by
  intro i
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15


theorem grid_zero (i : Fin 16) (j : Fin 21) (k : Fin 16) :
    difference (i.val : ℤ) (j.val : ℤ) (k.val : ℤ) = 0 := by
  have cast_id : (fun a : ℤ => (Int.cast a : ℤ)) = (fun a : ℤ => a) := by
    funext a
    simp
  simp only [difference, cast_id]
  rw [grid_value, checked i j k, sub_self]

end WastlundRankFiveDirect
