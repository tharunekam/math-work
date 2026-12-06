import PhaseRectangle65521Data

namespace W91.PhaseRectangle65521

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem h16 : piecesOK 256 (47816 : F) c (11270,15546) g16 (54980,6048) = true := by decide

theorem h17 : piecesOK 256 (47816 : F) c (5515,18869) g17 (11270,15546) = true := by decide

theorem h18 : piecesOK 256 (47816 : F) c (47220,60568) g18 (5515,18869) = true := by decide

theorem h19 : piecesOK 256 (47816 : F) c (43495,24788) g19 (47220,60568) = true := by decide

theorem h20 : piecesOK 256 (47816 : F) c (32753,45869) g20 (43495,24788) = true := by decide

theorem h21 : piecesOK 256 (47816 : F) c (55452,64167) g21 (32753,45869) = true := by decide

theorem h22 : piecesOK 256 (47816 : F) c (34164,27425) g22 (55452,64167) = true := by decide

theorem h23 : piecesOK 256 (47816 : F) c (62723,20727) g23 (34164,27425) = true := by decide

end W91.PhaseRectangle65521
