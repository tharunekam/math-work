import GhostHOneStepCandidate
import RankSixSquareRecurrence

noncomputable section
namespace WastlundGhostPhysicalSquareSix
open WastlundGhostPhysicalTriangle

/-- Conjecture 11 for an actual 6 by 6 iid exponential board on the
entire disk of convergence in the question. -/
theorem nonzero (z : ℂ) (hz : ‖z‖ < 6) : registeredIntegralValue 6 6 6 z ≠ 0 := by
  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result 6 6 6 (by decide)
    (by decide) (by decide) z (by norm_num <;> exact hz)
  change WastlundGhostH1Assembly.momentGF 6 6 6 z ≠ 0
  rw [← hv]
  exact WastlundRankSixSquareRecurrence.physical_nonzero z (by linarith) L h0 ho hd

end WastlundGhostPhysicalSquareSix
