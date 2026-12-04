import RankFiveDirectGridBase
namespace WastlundRankFiveDirect
open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked8 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (8 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 8 j.val r.val) := by
  decide +kernel

theorem checked9 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (9 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 9 j.val r.val) := by
  decide +kernel

theorem checked10 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (10 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 10 j.val r.val) := by
  decide +kernel

theorem checked11 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (11 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 11 j.val r.val) := by
  decide +kernel

end WastlundRankFiveDirect
