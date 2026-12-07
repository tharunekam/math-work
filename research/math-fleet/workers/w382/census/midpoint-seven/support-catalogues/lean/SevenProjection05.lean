import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers2503 (parent : Alternatives 2439 21 words2439) :
    Alternatives 2503 21 [13473809674459, 14299795358647, 14573321107639, 14573321107687, 14573321205979, 14573321236699] := by
  have table : words2439.filter (fun w => compatible w 2503) = [13473809674459, 14299795358647, 14573321107639, 14573321107687, 14573321205979, 14573321236699] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2507 (parent : Alternatives 2505 21 words2505) :
    Alternatives 2507 21 [] := by
  have table : words2505.filter (fun w => compatible w 2507) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2509 (parent : Alternatives 461 21 words461) :
    Alternatives 2509 21 [] := by
  have table : words461.filter (fun w => compatible w 2509) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2510 (parent : Alternatives 2506 21 words2506) :
    Alternatives 2510 21 [] := by
  have table : words2506.filter (fun w => compatible w 2510) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2515 (parent : Alternatives 2451 21 words2451) :
    Alternatives 2515 21 [] := by
  have table : words2451.filter (fun w => compatible w 2515) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2521 (parent : Alternatives 2457 21 words2457) :
    Alternatives 2521 21 [] := by
  have table : words2457.filter (fun w => compatible w 2521) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2522 (parent : Alternatives 2506 21 words2506) :
    Alternatives 2522 21 [] := by
  have table : words2506.filter (fun w => compatible w 2522) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2615 (parent : Alternatives 2103 21 words2103) :
    Alternatives 2615 21 [] := by
  have table : words2103.filter (fun w => compatible w 2615) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2619 (parent : Alternatives 571 21 words571) :
    Alternatives 2619 21 [] := by
  have table : words571.filter (fun w => compatible w 2619) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2663 (parent : Alternatives 2631 21 words2631) :
    Alternatives 2663 21 [] := by
  have table : words2631.filter (fun w => compatible w 2663) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2670 (parent : Alternatives 2638 21 words2638) :
    Alternatives 2670 21 [] := by
  have table : words2638.filter (fun w => compatible w 2670) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2675 (parent : Alternatives 2643 21 words2643) :
    Alternatives 2675 21 [] := by
  have table : words2643.filter (fun w => compatible w 2675) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2678 (parent : Alternatives 2674 21 words2674) :
    Alternatives 2678 21 [26433221088925, 26437461530269, 26450396763805] := by
  have table : words2674.filter (fun w => compatible w 2678) = [26433221088925, 26437461530269, 26450396763805] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2711 (parent : Alternatives 2710 21 words2710) :
    Alternatives 2711 21 [] := by
  have table : words2710.filter (fun w => compatible w 2711) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2715 (parent : Alternatives 2587 21 words2587) :
    Alternatives 2715 21 [3885126933677] := by
  have table : words2587.filter (fun w => compatible w 2715) = [3885126933677] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2717 (parent : Alternatives 2701 21 words2701) :
    Alternatives 2717 21 [] := by
  have table : words2701.filter (fun w => compatible w 2717) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
