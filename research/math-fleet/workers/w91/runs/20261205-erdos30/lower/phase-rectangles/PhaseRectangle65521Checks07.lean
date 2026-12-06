import PhaseRectangle65521Data

namespace W91.PhaseRectangle65521

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem h56 : piecesOK 256 (47816 : F) c (59996,3354) g56 (42323,14087) = true := by decide

theorem h57 : piecesOK 256 (47816 : F) c (24775,13333) g57 (59996,3354) = true := by decide

theorem h58 : piecesOK 256 (47816 : F) c (50423,63957) g58 (24775,13333) = true := by decide

theorem h59 : piecesOK 256 (47816 : F) c (6926,46070) g59 (50423,63957) = true := by decide

theorem h60 : piecesOK 256 (47816 : F) c (20492,38401) g60 (6926,46070) = true := by decide

theorem h61 : piecesOK 256 (47816 : F) c (55584,52784) g61 (20492,38401) = true := by decide

theorem h62 : piecesOK 256 (47816 : F) c (12789,3765) g62 (55584,52784) = true := by decide

theorem h63 : piecesOK 256 (47816 : F) c (16083,30927) g63 (12789,3765) = true := by decide

end W91.PhaseRectangle65521
