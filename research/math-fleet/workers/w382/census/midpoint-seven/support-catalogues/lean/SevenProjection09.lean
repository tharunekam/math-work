import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers3278 (parent : Alternatives 3276 21 words3276) :
    Alternatives 3278 21 [] := by
  have table : words3276.filter (fun w => compatible w 3278) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3289 (parent : Alternatives 2265 21 words2265) :
    Alternatives 3289 21 [] := by
  have table : words2265.filter (fun w => compatible w 3289) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3292 (parent : Alternatives 3276 21 words3276) :
    Alternatives 3292 21 [] := by
  have table : words3276.filter (fun w => compatible w 3292) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3299 (parent : Alternatives 3267 21 words3267) :
    Alternatives 3299 21 [] := by
  have table : words3267.filter (fun w => compatible w 3299) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3301 (parent : Alternatives 2277 21 words2277) :
    Alternatives 3301 21 [18335704094439] := by
  have table : words2277.filter (fun w => compatible w 3301) = [18335704094439] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3302 (parent : Alternatives 3270 21 words3270) :
    Alternatives 3302 21 [] := by
  have table : words3270.filter (fun w => compatible w 3302) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3305 (parent : Alternatives 3241 21 words3241) :
    Alternatives 3305 21 [] := by
  have table : words3241.filter (fun w => compatible w 3305) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3308 (parent : Alternatives 3276 21 words3276) :
    Alternatives 3308 21 [6918593806555] := by
  have table : words3276.filter (fun w => compatible w 3308) = [6918593806555] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3351 (parent : Alternatives 3349 21 words3349) :
    Alternatives 3351 21 [] := by
  have table : words3349.filter (fun w => compatible w 3351) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3355 (parent : Alternatives 2331 21 words2331) :
    Alternatives 3355 21 [] := by
  have table : words2331.filter (fun w => compatible w 3355) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3357 (parent : Alternatives 3349 21 words3349) :
    Alternatives 3357 21 [] := by
  have table : words3349.filter (fun w => compatible w 3357) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3371 (parent : Alternatives 3363 21 words3363) :
    Alternatives 3371 21 [15599502743735] := by
  have table : words3363.filter (fun w => compatible w 3371) = [15599502743735] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3379 (parent : Alternatives 3363 21 words3363) :
    Alternatives 3379 21 [] := by
  have table : words3363.filter (fun w => compatible w 3379) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3385 (parent : Alternatives 1337 21 words1337) :
    Alternatives 3385 21 [26953990067869, 26953990107862] := by
  have table : words1337.filter (fun w => compatible w 3385) = [26953990067869, 26953990107862] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3386 (parent : Alternatives 3130 21 words3130) :
    Alternatives 3386 21 [11547887028027, 15946798388893] := by
  have table : words3130.filter (fun w => compatible w 3386) = [11547887028027, 15946798388893] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3399 (parent : Alternatives 1351 21 words1351) :
    Alternatives 3399 21 [] := by
  have table : words1351.filter (fun w => compatible w 3399) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
