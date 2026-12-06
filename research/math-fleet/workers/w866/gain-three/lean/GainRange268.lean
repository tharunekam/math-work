import GainBases229
import GainBases271

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order268 : 268 ≤ capacity ((268-3)^2) :=
  capacity_of_certificate 268 (marks base269 72360 1 193 268) (by decide +kernel)

private theorem order269 : 269 ≤ capacity ((269-3)^2) :=
  capacity_of_certificate 269 (marks base269 72360 7 60 269) (by decide +kernel)

private theorem order270 : 270 ≤ capacity ((270-3)^2) :=
  capacity_of_certificate 270 (marks base271 73440 1 32 270) (by decide +kernel)

private theorem order271 : 271 ≤ capacity ((271-3)^2) :=
  capacity_of_certificate 271 (marks base271 73440 23 126 271) (by decide +kernel)

private theorem order272 : 272 ≤ capacity ((272-3)^2) :=
  capacity_of_certificate 272 (marks base277 76728 35 57 272) (by decide +kernel)

private theorem order273 : 273 ≤ capacity ((273-3)^2) :=
  capacity_of_certificate 273 (marks base281 78960 11 271 273) (by decide +kernel)

private theorem order274 : 274 ≤ capacity ((274-3)^2) :=
  capacity_of_certificate 274 (marks base281 78960 11 271 274) (by decide +kernel)

private theorem order275 : 275 ≤ capacity ((275-3)^2) :=
  capacity_of_certificate 275 (marks base277 76728 1 1 275) (by decide +kernel)

private theorem order276 : 276 ≤ capacity ((276-3)^2) :=
  capacity_of_certificate 276 (marks base277 76728 1 0 276) (by decide +kernel)

private theorem order277 : 277 ≤ capacity ((277-3)^2) :=
  capacity_of_certificate 277 (marks base281 78960 11 271 277) (by decide +kernel)

private theorem order278 : 278 ≤ capacity ((278-3)^2) :=
  capacity_of_certificate 278 (marks base281 78960 11 270 278) (by decide +kernel)

private theorem order279 : 279 ≤ capacity ((279-3)^2) :=
  capacity_of_certificate 279 (marks base281 78960 11 271 279) (by decide +kernel)

theorem range268 (m : ℕ) (hl : 268 ≤ m) (hh : m ≤ 279) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e268 : m = 268
  · subst m; exact order268
  by_cases e269 : m = 269
  · subst m; exact order269
  by_cases e270 : m = 270
  · subst m; exact order270
  by_cases e271 : m = 271
  · subst m; exact order271
  by_cases e272 : m = 272
  · subst m; exact order272
  by_cases e273 : m = 273
  · subst m; exact order273
  by_cases e274 : m = 274
  · subst m; exact order274
  by_cases e275 : m = 275
  · subst m; exact order275
  by_cases e276 : m = 276
  · subst m; exact order276
  by_cases e277 : m = 277
  · subst m; exact order277
  by_cases e278 : m = 278
  · subst m; exact order278
  have e : m = 279 := by omega
  subst m
  exact order279

end W866.GainThree
