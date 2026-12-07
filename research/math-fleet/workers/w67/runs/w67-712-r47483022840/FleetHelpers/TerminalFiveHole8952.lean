prelude
import FleetHelpers.TerminalFiveHole8952Blocks000
import FleetHelpers.TerminalFiveHole8952Blocks008
import FleetHelpers.TerminalFiveHole8952Blocks016
import FleetHelpers.TerminalFiveHole8952Blocks024
import FleetHelpers.TerminalFiveHole8952Blocks032
import FleetHelpers.TerminalFiveHole8952Blocks040
import FleetHelpers.TerminalFiveHole8952Blocks048
import FleetHelpers.TerminalFiveHole8952Blocks056
import FleetHelpers.TerminalFiveHole8952Blocks064
import FleetHelpers.TerminalFiveHole8952Blocks072
import FleetHelpers.TerminalFiveHole8952Blocks080
import FleetHelpers.TerminalFiveHole8952Blocks088

namespace FleetHelpers.TerminalFiveHole8952
open FleetHelpers.TerminalFiveHoleMatrix FleetHelpers.WordSampling

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def blocks : List (Block rows) := [
  block000, block001, block002, block003, block004, block005, block006, block007,
  block008, block009, block010, block011, block012, block013, block014, block015,
  block016, block017, block018, block019, block020, block021, block022, block023,
  block024, block025, block026, block027, block028, block029, block030, block031,
  block032, block033, block034, block035, block036, block037, block038, block039,
  block040, block041, block042, block043, block044, block045, block046, block047,
  block048, block049, block050, block051, block052, block053, block054, block055,
  block056, block057, block058, block059, block060, block061, block062, block063,
  block064, block065, block066, block067, block068, block069, block070, block071,
  block072, block073, block074, block075, block076, block077, block078, block079,
  block080, block081, block082, block083, block084, block085, block086, block087,
  block088, block089]

theorem strictCertificate :
    total rows (fun r => weight r * r.bound) < total blocks (fun b => b.lower) := by decide

/-- Exclusion for every positive integer denominator of the finite orbit average. -/
theorem impossible (denominator : Int) (positive : 0 < denominator) (value : Nat → Int)
    (box : ∀ c, c ∈ allColumns blocks → 0 ≤ value c.index ∧ value c.index ≤ denominator)
    (bounds : ∀ r, r ∈ rows → total (allColumns blocks) (fun c => entry r c * value c.index) ≤
      denominator * r.bound) : False :=
  excludesAssignment rows blocks strictCertificate denominator positive value box bounds

#print axioms strictCertificate
#print axioms impossible

end FleetHelpers.TerminalFiveHole8952
