import IntegerSchurCertificate

namespace WastlundSquareSchurRank6
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
open WastlundIntegerSchur

def coefficients : List ℤ := [1620000000, -15165900000, 65616156000, -174095170560, 316962860000, -419811608250, 418399725570, -320045770712, 189834468056, -87521249032, 31185356781, -8453349540, 1690583211, -235778688, 20516976, -839808]

theorem certified : checks 15 coefficients = true := by decide +kernel

theorem closed_disk (u : ℂ) (hu : ‖u‖ ≤ 1) : value u coefficients ≠ 0 :=
  nonzero 15 coefficients certified u hu

end WastlundSquareSchurRank6
