import GhostHOneStepCandidate
import SquareClear11Result
noncomputable section
namespace WastlundPhysicalSquare11
theorem nonzero (z : ℂ) (hz : ‖z‖ < 11) : WastlundGhostPhysicalTriangle.registeredIntegralValue 11 11 11 z ≠ 0 := by
  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result 11 11 11 (by decide) (by decide) (by decide) z (by norm_num <;> exact hz)
  change WastlundGhostH1Assembly.momentGF 11 11 11 z ≠ 0
  rw [←hv]
  exact WastlundSquareClear11.r1 z hz.le L h0 ho hd
end WastlundPhysicalSquare11
