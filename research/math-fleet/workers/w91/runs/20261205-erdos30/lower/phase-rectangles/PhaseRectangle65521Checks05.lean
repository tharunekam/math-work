import PhaseRectangle65521Data

namespace W91.PhaseRectangle65521

open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

local instance : Fact (Nat.Prime 65521) := ⟨by norm_num⟩

theorem h40 : piecesOK 256 (47816 : F) c (47790,35944) g40 (5712,16046) = true := by decide

theorem h41 : piecesOK 256 (47816 : F) c (15218,14270) g41 (47790,35944) = true := by decide

theorem h42 : piecesOK 256 (47816 : F) c (32075,50941) g42 (15218,14270) = true := by decide

theorem h43 : piecesOK 256 (47816 : F) c (29812,5413) g43 (32075,50941) = true := by decide

theorem h44 : piecesOK 256 (47816 : F) c (16897,20598) g44 (29812,5413) = true := by decide

theorem h45 : piecesOK 256 (47816 : F) c (9701,7625) g45 (16897,20598) = true := by decide

theorem h46 : piecesOK 256 (47816 : F) c (48715,11770) g46 (9701,7625) = true := by decide

theorem h47 : piecesOK 256 (47816 : F) c (37456,913) g47 (48715,11770) = true := by decide

end W91.PhaseRectangle65521
