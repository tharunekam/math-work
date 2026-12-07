import RankFiveDirectGridBase
namespace WastlundRankFiveDirect
open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked0 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (0 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 0 j.val r.val) := by
  decide +kernel

theorem checked1 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (1 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 1 j.val r.val) := by
  decide +kernel

theorem checked2 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (2 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 2 j.val r.val) := by
  decide +kernel

theorem checked3 : ∀ (j : Fin 21) (k : Fin 16),
    let m := (3 : ℤ)+5
    let n := (j.val : ℤ)+5
    let q := m*n
    9765625*forwardNumerator m n (q*(k.val:ℤ)) =
      horizon n*(q*q*q*q*q)*horner (5*(k.val : ℤ)) (fun r : Dim => cell partialXY 3 j.val r.val) := by
  decide +kernel

end WastlundRankFiveDirect
