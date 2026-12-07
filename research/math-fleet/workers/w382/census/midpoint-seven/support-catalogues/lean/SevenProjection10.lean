import SevenSourceWords

namespace Erdos142Interval90.SevenProjection
open Erdos142Interval90.CentralFibre Erdos142Interval90.PhysicalChoices
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem covers3403 (parent : Alternatives 1355 21 words1355) :
    Alternatives 3403 21 [] := by
  have table : words1355.filter (fun w => compatible w 3403) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3405 (parent : Alternatives 3397 21 words3397) :
    Alternatives 3405 21 [] := by
  have table : words3397.filter (fun w => compatible w 3405) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3406 (parent : Alternatives 1358 21 words1358) :
    Alternatives 3406 21 [] := by
  have table : words1358.filter (fun w => compatible w 3406) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3427 (parent : Alternatives 2403 21 words2403) :
    Alternatives 3427 21 [] := by
  have table : words2403.filter (fun w => compatible w 3427) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3433 (parent : Alternatives 1385 21 words1385) :
    Alternatives 3433 21 [27163727321751, 27163727321755, 27163727321757, 28603257549526, 28603257742231, 28603257746071, 28603257746311, 28603257746326, 28603257807574, 28793642277047] := by
  have table : words1385.filter (fun w => compatible w 3433) = [27163727321751, 27163727321755, 27163727321757, 28603257549526, 28603257742231, 28603257746071, 28603257746311, 28603257746326, 28603257807574, 28793642277047] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3434 (parent : Alternatives 3178 21 words3178) :
    Alternatives 3434 21 [10457830249117] := by
  have table : words3178.filter (fun w => compatible w 3434) = [10457830249117] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3463 (parent : Alternatives 2439 21 words2439) :
    Alternatives 3463 21 [14573321107687] := by
  have table : words2439.filter (fun w => compatible w 3463) = [14573321107687] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3467 (parent : Alternatives 3211 21 words3211) :
    Alternatives 3467 21 [] := by
  have table : words3211.filter (fun w => compatible w 3467) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3469 (parent : Alternatives 3468 21 words3468) :
    Alternatives 3469 21 [14348099525869, 14416280258743] := by
  have table : words3468.filter (fun w => compatible w 3469) = [14348099525869, 14416280258743] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3470 (parent : Alternatives 3468 21 words3468) :
    Alternatives 3470 21 [16012505515879, 16012505515886] := by
  have table : words3468.filter (fun w => compatible w 3470) = [16012505515879, 16012505515886] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3477 (parent : Alternatives 3349 21 words3349) :
    Alternatives 3477 21 [19134499043511, 23177293609323] := by
  have table : words3349.filter (fun w => compatible w 3477) = [19134499043511, 23177293609323] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3481 (parent : Alternatives 2457 21 words2457) :
    Alternatives 3481 21 [] := by
  have table : words2457.filter (fun w => compatible w 3481) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3484 (parent : Alternatives 3468 21 words3468) :
    Alternatives 3484 21 [] := by
  have table : words3468.filter (fun w => compatible w 3484) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3491 (parent : Alternatives 3363 21 words3363) :
    Alternatives 3491 21 [24208372410843, 24801574460653] := by
  have table : words3363.filter (fun w => compatible w 3491) = [24208372410843, 24801574460653] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3497 (parent : Alternatives 3241 21 words3241) :
    Alternatives 3497 21 [] := by
  have table : words3241.filter (fun w => compatible w 3497) = [] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

theorem covers3505 (parent : Alternatives 1457 21 words1457) :
    Alternatives 3505 21 [18157897110199, 22692845655783, 26953453261495, 26953990067869, 26953990084327, 26953990099639, 26953990099687, 26953990117021, 26953990129309, 26953990132381, 26953990132405, 26987175702073] := by
  have table : words1457.filter (fun w => compatible w 3505) = [18157897110199, 22692845655783, 26953453261495, 26953990067869, 26953990084327, 26953990099639, 26953990099687, 26953990117021, 26953990129309, 26953990132381, 26953990132405, 26987175702073] := by
    decide +kernel
  rw [← table]
  exact restrict (by decide) (by decide +kernel) parent

end Erdos142Interval90.SevenProjection
