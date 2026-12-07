import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers2759 (parent : Alternatives 2631 21 words2631) :
    Alternatives 2759 21 [] := by
  have table : words2631.filter (fun w => compatible w 2759) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2766 (parent : Alternatives 2638 21 words2638) :
    Alternatives 2766 21 [] := by
  have table : words2638.filter (fun w => compatible w 2766) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2771 (parent : Alternatives 2643 21 words2643) :
    Alternatives 2771 21 [] := by
  have table : words2643.filter (fun w => compatible w 2771) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2774 (parent : Alternatives 2710 21 words2710) :
    Alternatives 2774 21 [] := by
  have table : words2710.filter (fun w => compatible w 2774) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2778 (parent : Alternatives 2650 21 words2650) :
    Alternatives 2778 21 [] := by
  have table : words2650.filter (fun w => compatible w 2778) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2780 (parent : Alternatives 2764 21 words2764) :
    Alternatives 2780 21 [15676018272731] := by
  have table : words2764.filter (fun w => compatible w 2780) = [15676018272731] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2839 (parent : Alternatives 791 21 words791) :
    Alternatives 2839 21 [] := by
  have table : words791.filter (fun w => compatible w 2839) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2843 (parent : Alternatives 795 21 words795) :
    Alternatives 2843 21 [] := by
  have table : words795.filter (fun w => compatible w 2843) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2845 (parent : Alternatives 797 21 words797) :
    Alternatives 2845 21 [] := by
  have table : words797.filter (fun w => compatible w 2845) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2859 (parent : Alternatives 2858 21 words2858) :
    Alternatives 2859 21 [] := by
  have table : words2858.filter (fun w => compatible w 2859) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2867 (parent : Alternatives 819 21 words819) :
    Alternatives 2867 21 [] := by
  have table : words819.filter (fun w => compatible w 2867) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2873 (parent : Alternatives 2865 21 words2865) :
    Alternatives 2873 21 [] := by
  have table : words2865.filter (fun w => compatible w 2873) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2874 (parent : Alternatives 2858 21 words2858) :
    Alternatives 2874 21 [2812424035565, 2812424050925, 3894755794157, 3894755809517, 3911667227885, 3911667243245] := by
  have table : words2858.filter (fun w => compatible w 2874) = [2812424035565, 2812424050925, 3894755794157, 3894755809517, 3911667227885, 3911667243245] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2887 (parent : Alternatives 2631 21 words2631) :
    Alternatives 2887 21 [] := by
  have table : words2631.filter (fun w => compatible w 2887) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2894 (parent : Alternatives 2638 21 words2638) :
    Alternatives 2894 21 [13352742972875, 27525165094631] := by
  have table : words2638.filter (fun w => compatible w 2894) = [13352742972875, 27525165094631] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2899 (parent : Alternatives 2643 21 words2643) :
    Alternatives 2899 21 [22486605598101] := by
  have table : words2643.filter (fun w => compatible w 2899) = [22486605598101] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
