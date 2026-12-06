import Bounds139
import SevenCases139
import Kernel139P001Root
import Kernel139P010Root
import Kernel139P011Root
import Kernel139P012Root
import Kernel139P013Root
import Kernel139P014Root
import Kernel139P015Root
import Kernel139P020Root
import Kernel139P023Root
import Kernel139P024Root
import Kernel139P100Root
import Kernel139P101Root
import Kernel139P102Root
import Kernel139P103Root
import Kernel139P105Root
import Kernel139P130Root
import Kernel139P131Root
import Kernel139P135Root

/-! Join all eighteen certified source classes with the canonical cutoff theorem. -/

namespace Fleet687.Exact139

theorem exact_on_interval {x : ℕ} (lo : 139 ≤ x) (hi : x ≤ 148) : Erdos687.Y x = 413 := by
  exact Fleet687.Bounds139.exact_of_even (Fleet687.AlignSeven139.even_of_sources
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r0_p7r1
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r1_p7r0
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r1_p7r1
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r1_p7r2
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r1_p7r3
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r1_p7r4
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r1_p7r5
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r2_p7r0
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r2_p7r3
    Fleet687.Exact139.blocked_p2r0_p3r0_p5r2_p7r4
    Fleet687.Exact139.blocked_p2r0_p3r1_p5r0_p7r0
    Fleet687.Exact139.blocked_p2r0_p3r1_p5r0_p7r1
    Fleet687.Exact139.blocked_p2r0_p3r1_p5r0_p7r2
    Fleet687.Exact139.blocked_p2r0_p3r1_p5r0_p7r3
    Fleet687.Exact139.blocked_p2r0_p3r1_p5r0_p7r5
    Fleet687.Exact139.blocked_p2r0_p3r1_p5r3_p7r0
    Fleet687.Exact139.blocked_p2r0_p3r1_p5r3_p7r1
    Fleet687.Exact139.blocked_p2r0_p3r1_p5r3_p7r5) lo hi

#print axioms exact_on_interval

end Fleet687.Exact139
