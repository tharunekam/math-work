import PhaseRectangle65521Data

namespace W91.PhaseRectangle65521

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem h0 : piecesOK 256 (47816 : F) c (58130,42704) g0 (43549,51612) = true := by decide

theorem h1 : piecesOK 256 (47816 : F) c (40590,55754) g1 (58130,42704) = true := by decide

theorem h2 : piecesOK 256 (47816 : F) c (58202,53854) g2 (40590,55754) = true := by decide

theorem h3 : piecesOK 256 (47816 : F) c (42559,7328) g3 (58202,53854) = true := by decide

theorem h4 : piecesOK 256 (47816 : F) c (3058,34376) g4 (42559,7328) = true := by decide

theorem h5 : piecesOK 256 (47816 : F) c (8994,61322) g5 (3058,34376) = true := by decide

theorem h6 : piecesOK 256 (47816 : F) c (36202,29181) g6 (8994,61322) = true := by decide

theorem h7 : piecesOK 256 (47816 : F) c (39788,50316) g7 (36202,29181) = true := by decide

end W91.PhaseRectangle65521
