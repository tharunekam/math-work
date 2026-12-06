import PhaseRectangle65521Data

namespace W91.PhaseRectangle65521

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem h48 : piecesOK 256 (47816 : F) c (35179,12650) g48 (37456,913) = true := by decide

theorem h49 : piecesOK 256 (47816 : F) c (8641,13219) g49 (35179,12650) = true := by decide

theorem h50 : piecesOK 256 (47816 : F) c (53498,12172) g50 (8641,13219) = true := by decide

theorem h51 : piecesOK 256 (47816 : F) c (17195,53264) g51 (53498,12172) = true := by decide

theorem h52 : piecesOK 256 (47816 : F) c (34152,44907) g52 (17195,53264) = true := by decide

theorem h53 : piecesOK 256 (47816 : F) c (4467,33834) g53 (34152,44907) = true := by decide

theorem h54 : piecesOK 256 (47816 : F) c (9423,270) g54 (4467,33834) = true := by decide

theorem h55 : piecesOK 256 (47816 : F) c (42323,14087) g55 (9423,270) = true := by decide

end W91.PhaseRectangle65521
