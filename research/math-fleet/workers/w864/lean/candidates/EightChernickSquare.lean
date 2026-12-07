import OMAStatements.S_mse_3336724
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt

namespace MathFleet.W864

private def F (t : ℕ) : ℕ :=
  18432 * t + 113236992 * t ^ 2 + 298025091072 * t ^ 3 + 365404178350080 * t ^ 4 + 215286180067934208 * t ^ 5 + 60794205031888846848 * t ^ 6 + 7741145005326040301568 * t ^ 7 + 344649238497994142121984 * t ^ 8

private def R (t : ℤ) : ℤ :=
  -37915175 + 9247039488 * t + 7736527945728 * t ^ 2 + 3456658399297536 * t ^ 3 + 307792887033102336 * t ^ 4

private def U (t : ℤ) : ℤ :=
  -1437560495280625 + 706272790419652608 * t + 532282229966298415104 * t ^ 2 + 200960170671513576407040 * t ^ 3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small_cases :
    ∀ t : Fin 126, t.val = 0 ∨ (F t.val).sqrt ^ 2 ≠ F t.val := by
  decide +kernel

/-- For every positive eligible parameter in the eight-factor extended
Chernick family, subtracting one from the product gives a nonsquare. -/
theorem eight_chernick_square_exclusion (t k : ℕ) (ht : 0 < t) :
    (96 * t + 1) * (192 * t + 1) * (288 * t + 1) * (576 * t + 1) * (1152 * t + 1) * (2304 * t + 1) * (4608 * t + 1) * (9216 * t + 1) ≠ k ^ 2 + 1 := by
  intro hprod
  have hpoly : (96 * t + 1) * (192 * t + 1) * (288 * t + 1) * (576 * t + 1) * (1152 * t + 1) * (2304 * t + 1) * (4608 * t + 1) * (9216 * t + 1) = F t + 1 := by
    unfold F
    ring
  have hf : F t = k ^ 2 := by omega
  by_cases hsmall : t < 126
  · rcases small_cases ⟨t, hsmall⟩ with hz | hn
    · exact (Nat.ne_of_gt ht) hz
    · change (F t).sqrt ^ 2 ≠ F t at hn
      apply hn
      rw [hf, Nat.sqrt_eq']
  · have ht126 : (126 : ℤ) ≤ (t : ℤ) := by
      exact_mod_cast (Nat.le_of_not_gt hsmall)
    let z : ℤ := (t : ℤ) - 126
    have hz : 0 ≤ z := by dsimp [z]; omega
    have htz : (t : ℤ) = z + 126 := by dsimp [z]; ring
    have hR : 0 < R (t : ℤ) := by
      rw [htz]
      have expand : R (z + 126) =
          77585304267486304891581913 + 2462970652442772506320896 * z + 29320425871836658532352 * z ^ 2 + 155131071723082874880 * z ^ 3 + 307792887033102336 * z ^ 4 := by
        unfold R
        ring
      rw [expand]
      positivity
    have hU : 0 < U (t : ℤ) := by
      rw [htz]
      have expand : U (z + 126) =
          402004352968871520904828186127 + 9571465144571072914734759936 * z + 75963476796062098180276224 * z ^ 2 + 200960170671513576407040 * z ^ 3 := by
        unfold U
        ring
      rw [expand]
      positivity
    have hGap : 0 < ((R (t : ℤ) + 2599) ^ 2 - (R (t : ℤ)) ^ 2 - U (t : ℤ)) := by
      rw [htz]
      have expand : ((R (z + 126) + 2599) ^ 2 - (R (z + 126)) ^ 2 - U (z + 126)) =
          1284058613522291921621352448 + 3231056306826458573121257472 * z + 76444096885744852870889472 * z ^ 2 + 605411140145071207219200 * z ^ 3 + 1599907426798065942528 * z ^ 4 := by
        unfold R U
        ring
      rw [expand]
      positivity
    have hcast : ((F t : ℕ) : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast hf
    unfold F at hcast
    push_cast at hcast
    have hidentity : (524288 * (k : ℤ)) ^ 2 = R (t : ℤ) ^ 2 + U (t : ℤ) := by
      calc
        _ = (524288 : ℤ) ^ 2 * (k : ℤ) ^ 2 := by ring
        _ = _ := by rw [← hcast]; unfold R U; ring
    have hk : 0 ≤ 524288 * (k : ℤ) := by positivity
    have hlow : R (t : ℤ) < 524288 * (k : ℤ) := by
      by_contra! bad
      have hs := mul_self_le_mul_self hk bad
      nlinarith only [hidentity, hU, hs]
    have hhigh : 524288 * (k : ℤ) < R (t : ℤ) + 2599 := by
      by_contra! bad
      have hs := mul_self_le_mul_self (show 0 ≤ R (t : ℤ) + 2599 by linarith) bad
      nlinarith only [hidentity, hGap, hs]
    have lattice : ∃ v : ℤ, 524288 * (k : ℤ) - R (t : ℤ) = 8192 * v + 2599 := by
      refine ⟨64 * (k : ℤ) + 4628 - (1128789 * (t : ℤ) + 944400384 * (t : ℤ) ^ 2 + 421955371008 * (t : ℤ) ^ 3 + 37572373905408 * (t : ℤ) ^ 4), ?_⟩
      unfold R
      ring
    obtain ⟨v, hv⟩ := lattice
    omega

end MathFleet.W864
