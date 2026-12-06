import PhaseRectangle65521Data

namespace W91.PhaseRectangle65521

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem h8 : piecesOK 256 (47816 : F) c (11051,13698) g8 (39788,50316) = true := by decide

theorem h9 : piecesOK 256 (47816 : F) c (56914,17668) g9 (11051,13698) = true := by decide

theorem h10 : piecesOK 256 (47816 : F) c (57436,11274) g10 (56914,17668) = true := by decide

theorem h11 : piecesOK 256 (47816 : F) c (34655,45467) g11 (57436,11274) = true := by decide

theorem h12 : piecesOK 256 (47816 : F) c (53558,23818) g12 (34655,45467) = true := by decide

theorem h13 : piecesOK 256 (47816 : F) c (24319,13478) g13 (53558,23818) = true := by decide

theorem h14 : piecesOK 256 (47816 : F) c (55288,40810) g14 (24319,13478) = true := by decide

theorem h15 : piecesOK 256 (47816 : F) c (54980,6048) g15 (55288,40810) = true := by decide

end W91.PhaseRectangle65521
