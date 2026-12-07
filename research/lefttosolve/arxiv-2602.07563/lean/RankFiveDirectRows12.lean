import RankFiveDirectGridBase
namespace WastlundRankFiveDirect
open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked12 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (12 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 12 j.val r.val) := by
  decide +kernel

theorem checked13 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (13 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 13 j.val r.val) := by
  decide +kernel

theorem checked14 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (14 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 14 j.val r.val) := by
  decide +kernel

theorem checked15 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (15 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 15 j.val r.val) := by
  decide +kernel

end WastlundRankFiveDirect
