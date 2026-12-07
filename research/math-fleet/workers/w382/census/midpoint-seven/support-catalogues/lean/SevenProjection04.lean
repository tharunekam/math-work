import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers1894 (parent : Alternatives 1638 21 words1638) :
    Alternatives 1894 21 [] := by
  have table : words1638.filter (fun w => compatible w 1894) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1898 (parent : Alternatives 1834 21 words1834) :
    Alternatives 1898 21 [11589738914231, 11589801821111] := by
  have table : words1834.filter (fun w => compatible w 1898) = [11589738914231, 11589801821111] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers1900 (parent : Alternatives 1644 21 words1644) :
    Alternatives 1900 21 [7294168421047, 7569180525495, 8112812103325] := by
  have table : words1644.filter (fun w => compatible w 1900) = [7294168421047, 7569180525495, 8112812103325] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2231 (parent : Alternatives 2103 21 words2103) :
    Alternatives 2231 21 [] := by
  have table : words2103.filter (fun w => compatible w 2231) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2267 (parent : Alternatives 219 21 words219) :
    Alternatives 2267 21 [] := by
  have table : words219.filter (fun w => compatible w 2267) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2279 (parent : Alternatives 2277 21 words2277) :
    Alternatives 2279 21 [] := by
  have table : words2277.filter (fun w => compatible w 2279) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2285 (parent : Alternatives 2277 21 words2277) :
    Alternatives 2285 21 [] := by
  have table : words2277.filter (fun w => compatible w 2285) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2363 (parent : Alternatives 2331 21 words2331) :
    Alternatives 2363 21 [] := by
  have table : words2331.filter (fun w => compatible w 2363) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2395 (parent : Alternatives 2331 21 words2331) :
    Alternatives 2395 21 [] := by
  have table : words2331.filter (fun w => compatible w 2395) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2411 (parent : Alternatives 2403 21 words2403) :
    Alternatives 2411 21 [] := by
  have table : words2403.filter (fun w => compatible w 2411) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2419 (parent : Alternatives 2403 21 words2403) :
    Alternatives 2419 21 [] := by
  have table : words2403.filter (fun w => compatible w 2419) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2455 (parent : Alternatives 2451 21 words2451) :
    Alternatives 2455 21 [] := by
  have table : words2451.filter (fun w => compatible w 2455) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2459 (parent : Alternatives 2457 21 words2457) :
    Alternatives 2459 21 [] := by
  have table : words2457.filter (fun w => compatible w 2459) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2461 (parent : Alternatives 2457 21 words2457) :
    Alternatives 2461 21 [] := by
  have table : words2457.filter (fun w => compatible w 2461) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2483 (parent : Alternatives 2451 21 words2451) :
    Alternatives 2483 21 [] := by
  have table : words2451.filter (fun w => compatible w 2483) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers2489 (parent : Alternatives 2457 21 words2457) :
    Alternatives 2489 21 [14432648837959] := by
  have table : words2457.filter (fun w => compatible w 2489) = [14432648837959] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
