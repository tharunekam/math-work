import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_608 : List (ℕ × ℕ) := [(217963,29201953),(217973,29201954)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_608 : PLift (W854.LastRank19.Checked 278396928 29180367 offsets1_608) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q557229783 : Nat.primeCounting' 557229783 = 29204652 :=
  W854.LastRank19.point 217963 29201953 W854.LastRank19.boundary608 checked1_608.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q557229802 : Nat.primeCounting' 557229802 = 29204653 :=
  W854.LastRank19.point 217973 29201954 W854.LastRank19.boundary608 checked1_608.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_612 : List (ℕ × ℕ) := [(125021,29296901),(125030,29296902)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_612 : PLift (W854.LastRank19.Checked 279445504 29284526 offsets1_612) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q559141050 : Nat.primeCounting' 559141050 = 29299600 :=
  W854.LastRank19.point 125021 29296901 W854.LastRank19.boundary612 checked1_612.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q559141069 : Nat.primeCounting' 559141069 = 29299601 :=
  W854.LastRank19.point 125030 29296902 W854.LastRank19.boundary612 checked1_612.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_615 : List (ℕ × ℕ) := [(240595,29386434),(240604,29386436)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_615 : PLift (W854.LastRank19.Checked 280231936 29362519 offsets1_615) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q560945062 : Nat.primeCounting' 560945062 = 29389133 :=
  W854.LastRank19.point 240595 29386434 W854.LastRank19.boundary615 checked1_615.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q560945081 : Nat.primeCounting' 560945081 = 29389135 :=
  W854.LastRank19.point 240604 29386436 W854.LastRank19.boundary615 checked1_615.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_619 : List (ℕ × ℕ) := [(42592,29470928),(42601,29470929)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_619 : PLift (W854.LastRank19.Checked 281280512 29466708 offsets1_619) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q562646208 : Nat.primeCounting' 562646208 = 29473627 :=
  W854.LastRank19.point 42592 29470928 W854.LastRank19.boundary619 checked1_619.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q562646227 : Nat.primeCounting' 562646227 = 29473628 :=
  W854.LastRank19.point 42601 29470929 W854.LastRank19.boundary619 checked1_619.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_622 : List (ℕ × ℕ) := [(58843,29550515),(58853,29550516)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_622 : PLift (W854.LastRank19.Checked 282066944 29544723 offsets1_622) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q564251575 : Nat.primeCounting' 564251575 = 29553214 :=
  W854.LastRank19.point 58843 29550515 W854.LastRank19.boundary622 checked1_622.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q564251594 : Nat.primeCounting' 564251594 = 29553215 :=
  W854.LastRank19.point 58853 29550516 W854.LastRank19.boundary622 checked1_622.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_625 : List (ℕ × ℕ) := [(28488,29625476),(28497,29625477)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_625 : PLift (W854.LastRank19.Checked 282853376 29622647 offsets1_625) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q565763728 : Nat.primeCounting' 565763728 = 29628175 :=
  W854.LastRank19.point 28488 29625476 W854.LastRank19.boundary625 checked1_625.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q565763747 : Nat.primeCounting' 565763747 = 29628176 :=
  W854.LastRank19.point 28497 29625477 W854.LastRank19.boundary625 checked1_625.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_627 : List (ℕ × ℕ) := [(216329,29696184),(216339,29696187)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_627 : PLift (W854.LastRank19.Checked 283377664 29674733 offsets1_627) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q567187987 : Nat.primeCounting' 567187987 = 29698883 :=
  W854.LastRank19.point 216329 29696184 W854.LastRank19.boundary627 checked1_627.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q567188006 : Nat.primeCounting' 567188006 = 29698886 :=
  W854.LastRank19.point 216339 29696187 W854.LastRank19.boundary627 checked1_627.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_630 : List (ℕ × ℕ) := [(101642,29762806),(101652,29762807)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_630 : PLift (W854.LastRank19.Checked 284164096 29752806 offsets1_630) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q568531477 : Nat.primeCounting' 568531477 = 29765505 :=
  W854.LastRank19.point 101642 29762806 W854.LastRank19.boundary630 checked1_630.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q568531496 : Nat.primeCounting' 568531496 = 29765506 :=
  W854.LastRank19.point 101652 29762807 W854.LastRank19.boundary630 checked1_630.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_632 : List (ℕ × ℕ) := [(210244,29825547),(210254,29825549)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_632 : PLift (W854.LastRank19.Checked 284688384 29804764 offsets1_632) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q569797257 : Nat.primeCounting' 569797257 = 29828246 :=
  W854.LastRank19.point 210244 29825547 W854.LastRank19.boundary632 checked1_632.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q569797276 : Nat.primeCounting' 569797276 = 29828248 :=
  W854.LastRank19.point 210254 29825549 W854.LastRank19.boundary632 checked1_632.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_635 : List (ℕ × ℕ) := [(19861,29884634),(19871,29884637)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_635 : PLift (W854.LastRank19.Checked 285474816 29882651 offsets1_635) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q570989355 : Nat.primeCounting' 570989355 = 29887333 :=
  W854.LastRank19.point 19861 29884634 W854.LastRank19.boundary635 checked1_635.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q570989374 : Nat.primeCounting' 570989374 = 29887336 :=
  W854.LastRank19.point 19871 29884637 W854.LastRank19.boundary635 checked1_635.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_637 : List (ℕ × ℕ) := [(56890,29940247),(56900,29940250)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_637 : PLift (W854.LastRank19.Checked 285999104 29934614 offsets1_637) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q572111989 : Nat.primeCounting' 572111989 = 29942946 :=
  W854.LastRank19.point 56890 29940247 W854.LastRank19.boundary637 checked1_637.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q572112008 : Nat.primeCounting' 572112008 = 29942949 :=
  W854.LastRank19.point 56900 29940250 W854.LastRank19.boundary637 checked1_637.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_639 : List (ℕ × ℕ) := [(60926,29992772),(60935,29992773)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_639 : PLift (W854.LastRank19.Checked 286523392 29986734 offsets1_639) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q573168636 : Nat.primeCounting' 573168636 = 29995471 :=
  W854.LastRank19.point 60926 29992772 W854.LastRank19.boundary639 checked1_639.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q573168655 : Nat.primeCounting' 573168655 = 29995472 :=
  W854.LastRank19.point 60935 29992773 W854.LastRank19.boundary639 checked1_639.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_641 : List (ℕ × ℕ) := [(35625,30042314),(35635,30042316)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_641 : PLift (W854.LastRank19.Checked 287047680 30038743 offsets1_641) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q574166611 : Nat.primeCounting' 574166611 = 30045013 :=
  W854.LastRank19.point 35625 30042314 W854.LastRank19.boundary641 checked1_641.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q574166630 : Nat.primeCounting' 574166630 = 30045015 :=
  W854.LastRank19.point 35635 30042316 W854.LastRank19.boundary641 checked1_641.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_642 : List (ℕ × ℕ) := [(244140,30088923),(244149,30088925)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_642 : PLift (W854.LastRank19.Checked 287309824 30064613 offsets1_642) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q575107928 : Nat.primeCounting' 575107928 = 30091622 :=
  W854.LastRank19.point 244140 30088923 W854.LastRank19.boundary642 checked1_642.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q575107947 : Nat.primeCounting' 575107947 = 30091624 :=
  W854.LastRank19.point 244149 30088925 W854.LastRank19.boundary642 checked1_642.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_644 : List (ℕ × ℕ) := [(162637,30132780),(162647,30132781)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_644 : PLift (W854.LastRank19.Checked 287834112 30116681 offsets1_644) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q575993499 : Nat.primeCounting' 575993499 = 30135479 :=
  W854.LastRank19.point 162637 30132780 W854.LastRank19.boundary644 checked1_644.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q575993518 : Nat.primeCounting' 575993518 = 30135480 :=
  W854.LastRank19.point 162647 30132781 W854.LastRank19.boundary644 checked1_644.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_646 : List (ℕ × ℕ) := [(54981,30174242),(54991,30174244)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_646 : PLift (W854.LastRank19.Checked 288358400 30168701 offsets1_646) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q576826763 : Nat.primeCounting' 576826763 = 30176941 :=
  W854.LastRank19.point 54981 30174242 W854.LastRank19.boundary646 checked1_646.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q576826782 : Nat.primeCounting' 576826782 = 30176943 :=
  W854.LastRank19.point 54991 30174244 W854.LastRank19.boundary646 checked1_646.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_647 : List (ℕ × ℕ) := [(186726,30213230),(186736,30213231)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_647 : PLift (W854.LastRank19.Checked 288620544 30194727 offsets1_647) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q577614541 : Nat.primeCounting' 577614541 = 30215929 :=
  W854.LastRank19.point 186726 30213230 W854.LastRank19.boundary647 checked1_647.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q577614560 : Nat.primeCounting' 577614560 = 30215930 :=
  W854.LastRank19.point 186736 30213231 W854.LastRank19.boundary647 checked1_647.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_649 : List (ℕ × ℕ) := [(32824,30249884),(32834,30249887)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_649 : PLift (W854.LastRank19.Checked 289144832 30246635 offsets1_649) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q578355313 : Nat.primeCounting' 578355313 = 30252583 :=
  W854.LastRank19.point 32824 30249884 W854.LastRank19.boundary649 checked1_649.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q578355332 : Nat.primeCounting' 578355332 = 30252586 :=
  W854.LastRank19.point 32834 30249887 W854.LastRank19.boundary649 checked1_649.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_650 : List (ℕ × ℕ) := [(118903,30284334),(118912,30284335)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_650 : PLift (W854.LastRank19.Checked 289406976 30272568 offsets1_650) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q579051758 : Nat.primeCounting' 579051758 = 30287033 :=
  W854.LastRank19.point 118903 30284334 W854.LastRank19.boundary650 checked1_650.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q579051777 : Nat.primeCounting' 579051777 = 30287034 :=
  W854.LastRank19.point 118912 30284335 W854.LastRank19.boundary650 checked1_650.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_651 : List (ℕ × ℕ) := [(184024,30316903),(184034,30316905)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_651 : PLift (W854.LastRank19.Checked 289669120 30298665 offsets1_651) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q579706289 : Nat.primeCounting' 579706289 = 30319602 :=
  W854.LastRank19.point 184024 30316903 W854.LastRank19.boundary651 checked1_651.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q579706308 : Nat.primeCounting' 579706308 = 30319604 :=
  W854.LastRank19.point 184034 30316905 W854.LastRank19.boundary651 checked1_651.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_652 : List (ℕ × ℕ) := [(231286,30347619),(231295,30347620)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_652 : PLift (W854.LastRank19.Checked 289931264 30324645 offsets1_652) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q580325100 : Nat.primeCounting' 580325100 = 30350318 :=
  W854.LastRank19.point 231286 30347619 W854.LastRank19.boundary652 checked1_652.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q580325119 : Nat.primeCounting' 580325119 = 30350319 :=
  W854.LastRank19.point 231295 30347620 W854.LastRank19.boundary652 checked1_652.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_653 : List (ℕ × ℕ) := [(260944,30376519),(260953,30376522)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_653 : PLift (W854.LastRank19.Checked 290193408 30350612 offsets1_653) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q580908704 : Nat.primeCounting' 580908704 = 30379218 :=
  W854.LastRank19.point 260944 30376519 W854.LastRank19.boundary653 checked1_653.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q580908723 : Nat.primeCounting' 580908723 = 30379221 :=
  W854.LastRank19.point 260953 30376522 W854.LastRank19.boundary653 checked1_653.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_655 : List (ℕ × ℕ) := [(11206,30403630),(11215,30403631)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_655 : PLift (W854.LastRank19.Checked 290717696 30402498 offsets1_655) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q581457804 : Nat.primeCounting' 581457804 = 30406329 :=
  W854.LastRank19.point 11206 30403630 W854.LastRank19.boundary655 checked1_655.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q581457823 : Nat.primeCounting' 581457823 = 30406330 :=
  W854.LastRank19.point 11215 30403631 W854.LastRank19.boundary655 checked1_655.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_656 : List (ℕ × ℕ) := [(6616,30429159),(6626,30429161),(249151,30453224),(249161,30453227)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_656 : PLift (W854.LastRank19.Checked 290979840 30428508 offsets1_656) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q581972913 : Nat.primeCounting' 581972913 = 30431858 :=
  W854.LastRank19.point 6616 30429159 W854.LastRank19.boundary656 checked1_656.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q581972932 : Nat.primeCounting' 581972932 = 30431860 :=
  W854.LastRank19.point 6626 30429161 W854.LastRank19.boundary656 checked1_656.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q582457983 : Nat.primeCounting' 582457983 = 30455923 :=
  W854.LastRank19.point 249151 30453224 W854.LastRank19.boundary656 checked1_656.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q582458002 : Nat.primeCounting' 582458002 = 30455926 :=
  W854.LastRank19.point 249161 30453227 W854.LastRank19.boundary656 checked1_656.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q582458002
