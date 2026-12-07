import GhostHOneStepCandidate
import RankFourDisk

noncomputable section
namespace WastlundGhostPhysicalRankFour
open WastlundGhostPhysicalTriangle WastlundRankFourRecurrence WastlundRankFourFormula

/-- Identification of the actual exponential-board integral with the explicit
rank-four degree-six numerator, with its ten natural denominator factors. -/
theorem numerator {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) (z : ℂ)
    (hz : ‖z‖ < ((m:ℝ)*n)/4) :
    denominator m n z * registeredIntegralValue 4 m n z = rawNumerator m n z := by
  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result 4 m n (by decide) hm hn z hz
  have hi := forwardNumerator_eq m n hm hn z L h0 ho hd
  have h1 : (n:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have h2 : (n:ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 2 by omega))
  have h3 : (n:ℂ)-3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 3 by omega))
  have h0n : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hhor : horizon (n:ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h2) h1) h0n
  apply mul_left_cancel₀ hhor
  rw [mul_assoc, numerator_identity, hv] at hi
  exact hi

/-- Conjecture 11 for all rectangular boards at matching size four,
stated for the physical integral, without a recurrence assumption. -/
theorem nonzero {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) (z : ℂ)
    (hz : ‖z‖ < ((m:ℝ)*n)/4) : registeredIntegralValue 4 m n z ≠ 0 := by
  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result 4 m n (by decide) hm hn z hz
  change WastlundGhostH1Assembly.momentGF 4 m n z ≠ 0
  rw [← hv]
  exact WastlundRankFourDisk.r1_H2 m n hm hn z hz L h0 ho hd

end WastlundGhostPhysicalRankFour
