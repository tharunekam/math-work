import GainBases421

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order436 : 436 ≤ capacity ((436-3)^2) :=
  capacity_of_certificate 436 (marks base443 196248 5 319 436) (by decide +kernel)

private theorem order437 : 437 ≤ capacity ((437-3)^2) :=
  capacity_of_certificate 437 (marks base443 196248 5 318 437) (by decide +kernel)

private theorem order438 : 438 ≤ capacity ((438-3)^2) :=
  capacity_of_certificate 438 (marks base439 192720 1 59 438) (by decide +kernel)

private theorem order439 : 439 ≤ capacity ((439-3)^2) :=
  capacity_of_certificate 439 (marks base439 192720 1 394 439) (by decide +kernel)

private theorem order440 : 440 ≤ capacity ((440-3)^2) :=
  capacity_of_certificate 440 (marks base443 196248 1 66 440) (by decide +kernel)

private theorem order441 : 441 ≤ capacity ((441-3)^2) :=
  capacity_of_certificate 441 (marks base443 196248 1 65 441) (by decide +kernel)

private theorem order442 : 442 ≤ capacity ((442-3)^2) :=
  capacity_of_certificate 442 (marks base443 196248 1 64 442) (by decide +kernel)

private theorem order443 : 443 ≤ capacity ((443-3)^2) :=
  capacity_of_certificate 443 (marks base443 196248 1 63 443) (by decide +kernel)

private theorem order444 : 444 ≤ capacity ((444-3)^2) :=
  capacity_of_certificate 444 (marks base449 201600 11 34 444) (by decide +kernel)

private theorem order445 : 445 ≤ capacity ((445-3)^2) :=
  capacity_of_certificate 445 (marks base449 201600 11 33 445) (by decide +kernel)

private theorem order446 : 446 ≤ capacity ((446-3)^2) :=
  capacity_of_certificate 446 (marks base449 201600 11 32 446) (by decide +kernel)

private theorem order447 : 447 ≤ capacity ((447-3)^2) :=
  capacity_of_certificate 447 (marks base449 201600 1 379 447) (by decide +kernel)

theorem range436 (m : ℕ) (hl : 436 ≤ m) (hh : m ≤ 447) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e436 : m = 436
  · subst m; exact order436
  by_cases e437 : m = 437
  · subst m; exact order437
  by_cases e438 : m = 438
  · subst m; exact order438
  by_cases e439 : m = 439
  · subst m; exact order439
  by_cases e440 : m = 440
  · subst m; exact order440
  by_cases e441 : m = 441
  · subst m; exact order441
  by_cases e442 : m = 442
  · subst m; exact order442
  by_cases e443 : m = 443
  · subst m; exact order443
  by_cases e444 : m = 444
  · subst m; exact order444
  by_cases e445 : m = 445
  · subst m; exact order445
  by_cases e446 : m = 446
  · subst m; exact order446
  have e : m = 447 := by omega
  subst m
  exact order447

end W866.GainThree
