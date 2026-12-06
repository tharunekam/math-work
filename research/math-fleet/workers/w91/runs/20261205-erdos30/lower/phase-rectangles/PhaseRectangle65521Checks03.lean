import PhaseRectangle65521Data

namespace W91.PhaseRectangle65521

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem h24 : piecesOK 256 (47816 : F) c (65115,60739) g24 (62723,20727) = true := by decide

theorem h25 : piecesOK 256 (47816 : F) c (52063,25275) g25 (65115,60739) = true := by decide

theorem h26 : piecesOK 256 (47816 : F) c (11046,50003) g26 (52063,25275) = true := by decide

theorem h27 : piecesOK 256 (47816 : F) c (32495,50939) g27 (11046,50003) = true := by decide

theorem h28 : piecesOK 256 (47816 : F) c (25911,43561) g28 (32495,50939) = true := by decide

theorem h29 : piecesOK 256 (47816 : F) c (26143,2333) g29 (25911,43561) = true := by decide

theorem h30 : piecesOK 256 (47816 : F) c (65143,35694) g30 (26143,2333) = true := by decide

theorem h31 : piecesOK 256 (47816 : F) c (62243,38313) g31 (65143,35694) = true := by decide

end W91.PhaseRectangle65521
