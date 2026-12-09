prelude
import WL26T020Closed
import WL26T021Closed
import WL26T022Closed
import WL26T023Closed
import WL26T024Closed
import WL26T025Closed
import WL26T026Closed
import WL26T027Closed
import WL26T028Closed
import WL26T029Closed
import WL26T030Closed
import WL26T031Closed
import WL26T032Closed
import WL26T033Closed
import WL26T034Closed
import WL26T035Closed
import WL26T036Closed
import WL26T037Closed
import WL26T038Closed
import WL26T039Closed
import WL26T040Closed
import Wilson26NumericCore

namespace Wilson26Proofs
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem outer40 : Wilson26ModularSearch.holds 1 26 1 := tile40
theorem outer39 : Wilson26ModularSearch.holds 2 25 2 := tile39
theorem outer38 : Wilson26ModularSearch.holds 3 24 6 := tile38
theorem outer37 : Wilson26ModularSearch.holds 4 23 30 := tile37
theorem outer36 : Wilson26ModularSearch.holds 5 22 210 := tile36
theorem outer35 : Wilson26ModularSearch.holds 6 21 2310 := tile35
theorem outer34 : Wilson26ModularSearch.holds 7 20 30030 := tile34
theorem outer33 : Wilson26ModularSearch.holds 8 19 510510 := tile33
theorem outer32 : Wilson26ModularSearch.holds 9 18 9699690 := tile32
theorem outer31 : Wilson26ModularSearch.holds 10 17 223092870 := tile31
theorem outer30 : Wilson26ModularSearch.holds 11 16 6469693230 := tile30
theorem outer29 : Wilson26ModularSearch.holds 12 15 200560490130 := tile29
theorem outer28 : Wilson26ModularSearch.holds 13 14 7420738134810 := tile28
theorem outer27 : Wilson26ModularSearch.holds 14 13 304250263527210 := tile27
theorem outer26 : Wilson26ModularSearch.holds 15 12 13082761331670030 := tile26
theorem outer25 : Wilson26ModularSearch.holds 16 11 614889782588491410 := tile25
theorem outer24 : Wilson26ModularSearch.holds 17 10 32589158477190044730 := tile24
theorem outer23 : Wilson26ModularSearch.holds 18 9 1922760350154212639070 := tile23
theorem outer22 : Wilson26ModularSearch.holds 19 8 117288381359406970983270 := tile22
theorem outer21 : Wilson26ModularSearch.holds 20 7 7858321551080267055879090 := tile21
theorem outer20 : Wilson26ModularSearch.holds 20 6 557940830126698960967415390 := tile20
theorem outer19 : Wilson26ModularSearch.holds 19 7 7858321551080267055879090 := Wilson26ModularSearch.branches 19 6 7858321551080267055879090 71 rfl outer20 outer21
theorem outer18 : Wilson26ModularSearch.holds 18 8 117288381359406970983270 := Wilson26ModularSearch.branches 18 7 117288381359406970983270 67 rfl outer19 outer22
theorem outer17 : Wilson26ModularSearch.holds 17 9 1922760350154212639070 := Wilson26ModularSearch.branches 17 8 1922760350154212639070 61 rfl outer18 outer23
theorem outer16 : Wilson26ModularSearch.holds 16 10 32589158477190044730 := Wilson26ModularSearch.branches 16 9 32589158477190044730 59 rfl outer17 outer24
theorem outer15 : Wilson26ModularSearch.holds 15 11 614889782588491410 := Wilson26ModularSearch.branches 15 10 614889782588491410 53 rfl outer16 outer25
theorem outer14 : Wilson26ModularSearch.holds 14 12 13082761331670030 := Wilson26ModularSearch.branches 14 11 13082761331670030 47 rfl outer15 outer26
theorem outer13 : Wilson26ModularSearch.holds 13 13 304250263527210 := Wilson26ModularSearch.branches 13 12 304250263527210 43 rfl outer14 outer27
theorem outer12 : Wilson26ModularSearch.holds 12 14 7420738134810 := Wilson26ModularSearch.branches 12 13 7420738134810 41 rfl outer13 outer28
theorem outer11 : Wilson26ModularSearch.holds 11 15 200560490130 := Wilson26ModularSearch.branches 11 14 200560490130 37 rfl outer12 outer29
theorem outer10 : Wilson26ModularSearch.holds 10 16 6469693230 := Wilson26ModularSearch.branches 10 15 6469693230 31 rfl outer11 outer30
theorem outer9 : Wilson26ModularSearch.holds 9 17 223092870 := Wilson26ModularSearch.branches 9 16 223092870 29 rfl outer10 outer31
theorem outer8 : Wilson26ModularSearch.holds 8 18 9699690 := Wilson26ModularSearch.branches 8 17 9699690 23 rfl outer9 outer32
theorem outer7 : Wilson26ModularSearch.holds 7 19 510510 := Wilson26ModularSearch.branches 7 18 510510 19 rfl outer8 outer33
theorem outer6 : Wilson26ModularSearch.holds 6 20 30030 := Wilson26ModularSearch.branches 6 19 30030 17 rfl outer7 outer34
theorem outer5 : Wilson26ModularSearch.holds 5 21 2310 := Wilson26ModularSearch.branches 5 20 2310 13 rfl outer6 outer35
theorem outer4 : Wilson26ModularSearch.holds 4 22 210 := Wilson26ModularSearch.branches 4 21 210 11 rfl outer5 outer36
theorem outer3 : Wilson26ModularSearch.holds 3 23 30 := Wilson26ModularSearch.branches 3 22 30 7 rfl outer4 outer37
theorem outer2 : Wilson26ModularSearch.holds 2 24 6 := Wilson26ModularSearch.branches 2 23 6 5 rfl outer3 outer38
theorem outer1 : Wilson26ModularSearch.holds 1 25 2 := Wilson26ModularSearch.branches 1 24 2 3 rfl outer2 outer39
theorem outer0 : Wilson26ModularSearch.holds 0 26 1 := Wilson26ModularSearch.branches 0 25 1 2 rfl outer1 outer40
theorem complete : Wilson26Core.reject Wilson26Core.cap Wilson26Core.allowed 26 1 = true :=
  Wilson26ModularSearch.sound _ _ _ _ outer0
#print axioms complete
end Wilson26Proofs
