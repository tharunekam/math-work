import PhaseRectangle65521Data

namespace W91.PhaseRectangle65521

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem h32 : piecesOK 256 (47816 : F) c (21904,34422) g32 (62243,38313) = true := by decide

theorem h33 : piecesOK 256 (47816 : F) c (26885,45832) g33 (21904,34422) = true := by decide

theorem h34 : piecesOK 256 (47816 : F) c (26938,60375) g34 (26885,45832) = true := by decide

theorem h35 : piecesOK 256 (47816 : F) c (38565,62030) g35 (26938,60375) = true := by decide

theorem h36 : piecesOK 256 (47816 : F) c (32609,1382) g36 (38565,62030) = true := by decide

theorem h37 : piecesOK 256 (47816 : F) c (55246,11980) g37 (32609,1382) = true := by decide

theorem h38 : piecesOK 256 (47816 : F) c (58344,38734) g38 (55246,11980) = true := by decide

theorem h39 : piecesOK 256 (47816 : F) c (5712,16046) g39 (58344,38734) = true := by decide

end W91.PhaseRectangle65521
