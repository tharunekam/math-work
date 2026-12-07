import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_0 : List (ℕ × ℕ) := [(143083,23130)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_0 : PLift (W854.SingleRank18.Checked 0 0 offsets0_0) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q286167 : Nat.primeCounting' 286167 = 24931 :=
  W854.SingleRank18.point 143083 23130 W854.SingleRank18.boundary0 checked0_0.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_1 : List (ℕ × ℕ) := [(55315,49911),(55323,49912)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_1 : PLift (W854.SingleRank18.Checked 262144 41589 offsets0_1) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q634919 : Nat.primeCounting' 634919 = 51712 :=
  W854.SingleRank18.point 55315 49911 W854.SingleRank18.boundary1 checked0_1.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q634935 : Nat.primeCounting' 634935 = 51713 :=
  W854.SingleRank18.point 55323 49912 W854.SingleRank18.boundary1 checked0_1.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_2 : List (ℕ × ℕ) := [(32491,84918),(32499,84919)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_2 : PLift (W854.SingleRank18.Checked 524288 80224 offsets0_2) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1113559 : Nat.primeCounting' 1113559 = 86719 :=
  W854.SingleRank18.point 32491 84918 W854.SingleRank18.boundary2 checked0_2.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1113575 : Nat.primeCounting' 1113575 = 86720 :=
  W854.SingleRank18.point 32499 84919 W854.SingleRank18.boundary2 checked0_2.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_3 : List (ℕ × ℕ) := [(17734,119932),(50403,124491),(50411,124492)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_3 : PLift (W854.SingleRank18.Checked 786432 117467 offsets0_3) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1608332 : Nat.primeCounting' 1608332 = 121733 :=
  W854.SingleRank18.point 17734 119932 W854.SingleRank18.boundary3 checked0_3.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1673671 : Nat.primeCounting' 1673671 = 126292 :=
  W854.SingleRank18.point 50403 124491 W854.SingleRank18.boundary3 checked0_3.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1673687 : Nat.primeCounting' 1673687 = 126293 :=
  W854.SingleRank18.point 50411 124492 W854.SingleRank18.boundary3 checked0_3.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_4 : List (ℕ × ℕ) := [(104843,168169),(104851,168170)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_4 : PLift (W854.SingleRank18.Checked 1048576 153810 offsets0_4) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2306839 : Nat.primeCounting' 2306839 = 169970 :=
  W854.SingleRank18.point 104843 168169 W854.SingleRank18.boundary4 checked0_4.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2306855 : Nat.primeCounting' 2306855 = 169971 :=
  W854.SingleRank18.point 104851 168170 W854.SingleRank18.boundary4 checked0_4.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_5 : List (ℕ × ℕ) := [(154528,210357),(192123,215404),(192131,215406)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_5 : PLift (W854.SingleRank18.Checked 1310720 189507 offsets0_5) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2930497 : Nat.primeCounting' 2930497 = 212158 :=
  W854.SingleRank18.point 154528 210357 W854.SingleRank18.boundary5 checked0_5.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3005687 : Nat.primeCounting' 3005687 = 217205 :=
  W854.SingleRank18.point 192123 215404 W854.SingleRank18.boundary5 checked0_5.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3005703 : Nat.primeCounting' 3005703 = 217207 :=
  W854.SingleRank18.point 192131 215406 W854.SingleRank18.boundary5 checked0_5.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_6 : List (ℕ × ℕ) := [(148919,244675),(148928,244676)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_6 : PLift (W854.SingleRank18.Checked 1572864 224748 offsets0_6) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3443567 : Nat.primeCounting' 3443567 = 246476 :=
  W854.SingleRank18.point 148919 244675 W854.SingleRank18.boundary6 checked0_6.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3443584 : Nat.primeCounting' 3443584 = 246477 :=
  W854.SingleRank18.point 148928 244676 W854.SingleRank18.boundary6 checked0_6.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_7 : List (ℕ × ℕ) := [(45723,265664),(45731,265665)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_7 : PLift (W854.SingleRank18.Checked 1835008 259577 offsets0_7) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3761463 : Nat.primeCounting' 3761463 = 267465 :=
  W854.SingleRank18.point 45723 265664 W854.SingleRank18.boundary7 checked0_7.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3761479 : Nat.primeCounting' 3761479 = 267466 :=
  W854.SingleRank18.point 45731 265665 W854.SingleRank18.boundary7 checked0_7.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_8 : List (ℕ × ℕ) := [(29179,297961),(109498,308403),(109507,308405),(185651,318400),(185659,318402)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_8 : PLift (W854.SingleRank18.Checked 2097152 294146 offsets0_8) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4252662 : Nat.primeCounting' 4252662 = 299762 :=
  W854.SingleRank18.point 29179 297961 W854.SingleRank18.boundary8 checked0_8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4413301 : Nat.primeCounting' 4413301 = 310204 :=
  W854.SingleRank18.point 109498 308403 W854.SingleRank18.boundary8 checked0_8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4413319 : Nat.primeCounting' 4413319 = 310206 :=
  W854.SingleRank18.point 109507 308405 W854.SingleRank18.boundary8 checked0_8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4565607 : Nat.primeCounting' 4565607 = 320201 :=
  W854.SingleRank18.point 185651 318400 W854.SingleRank18.boundary8 checked0_8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4565623 : Nat.primeCounting' 4565623 = 320203 :=
  W854.SingleRank18.point 185659 318402 W854.SingleRank18.boundary8 checked0_8.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_9 : List (ℕ × ℕ) := [(29738,332225),(29748,332226)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_9 : PLift (W854.SingleRank18.Checked 2359296 328376 offsets0_9) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4778069 : Nat.primeCounting' 4778069 = 334026 :=
  W854.SingleRank18.point 29738 332225 W854.SingleRank18.boundary9 checked0_9.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4778088 : Nat.primeCounting' 4778088 = 334027 :=
  W854.SingleRank18.point 29748 332226 W854.SingleRank18.boundary9 checked0_9.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_10 : List (ℕ × ℕ) := [(83259,373156),(83267,373159)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_10 : PLift (W854.SingleRank18.Checked 2621440 362394 offsets0_10) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5409399 : Nat.primeCounting' 5409399 = 374957 :=
  W854.SingleRank18.point 83259 373156 W854.SingleRank18.boundary10 checked0_10.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5409415 : Nat.primeCounting' 5409415 = 374960 :=
  W854.SingleRank18.point 83267 373159 W854.SingleRank18.boundary10 checked0_10.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_11 : List (ℕ × ℕ) := [(15628,398093),(15636,398094),(259163,429321),(259171,429322)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_11 : PLift (W854.SingleRank18.Checked 2883584 396105 offsets0_11) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5798424 : Nat.primeCounting' 5798424 = 399894 :=
  W854.SingleRank18.point 15628 398093 W854.SingleRank18.boundary11 checked0_11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5798441 : Nat.primeCounting' 5798441 = 399895 :=
  W854.SingleRank18.point 15636 398094 W854.SingleRank18.boundary11 checked0_11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6285495 : Nat.primeCounting' 6285495 = 431122 :=
  W854.SingleRank18.point 259163 429321 W854.SingleRank18.boundary11 checked0_11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6285511 : Nat.primeCounting' 6285511 = 431123 :=
  W854.SingleRank18.point 259171 429322 W854.SingleRank18.boundary11 checked0_11.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_13 : List (ℕ × ℕ) := [(184187,486506),(184195,486507)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_13 : PLift (W854.SingleRank18.Checked 3407872 463080 offsets0_13) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7184119 : Nat.primeCounting' 7184119 = 488307 :=
  W854.SingleRank18.point 184187 486506 W854.SingleRank18.boundary13 checked0_13.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7184135 : Nat.primeCounting' 7184135 = 488308 :=
  W854.SingleRank18.point 184195 486507 W854.SingleRank18.boundary13 checked0_13.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_15 : List (ℕ × ℕ) := [(117379,544160),(117387,544162)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_15 : PLift (W854.SingleRank18.Checked 3932160 529451 offsets0_15) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8099079 : Nat.primeCounting' 8099079 = 545961 :=
  W854.SingleRank18.point 117379 544160 W854.SingleRank18.boundary15 checked0_15.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8099095 : Nat.primeCounting' 8099095 = 545963 :=
  W854.SingleRank18.point 117387 544162 W854.SingleRank18.boundary15 checked0_15.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_16 : List (ℕ × ℕ) := [(8961,563473),(8969,563474),(62789,570228),(62798,570230)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_16 : PLift (W854.SingleRank18.Checked 4194304 562362 offsets0_16) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8406530 : Nat.primeCounting' 8406530 = 565274 :=
  W854.SingleRank18.point 8961 563473 W854.SingleRank18.boundary16 checked0_16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8406547 : Nat.primeCounting' 8406547 = 565275 :=
  W854.SingleRank18.point 8969 563474 W854.SingleRank18.boundary16 checked0_16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8514187 : Nat.primeCounting' 8514187 = 572029 :=
  W854.SingleRank18.point 62789 570228 W854.SingleRank18.boundary16 checked0_16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8514205 : Nat.primeCounting' 8514205 = 572031 :=
  W854.SingleRank18.point 62798 570230 W854.SingleRank18.boundary16 checked0_16.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_17 : List (ℕ × ℕ) := [(54323,601988),(54331,601991)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_17 : PLift (W854.SingleRank18.Checked 4456448 595215 offsets0_17) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9021543 : Nat.primeCounting' 9021543 = 603789 :=
  W854.SingleRank18.point 54323 601988 W854.SingleRank18.boundary17 checked0_17.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9021559 : Nat.primeCounting' 9021559 = 603792 :=
  W854.SingleRank18.point 54331 601991 W854.SingleRank18.boundary17 checked0_17.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_18 : List (ℕ × ℕ) := [(254811,659525),(254819,659526)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_18 : PLift (W854.SingleRank18.Checked 4718592 627885 offsets0_18) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9946807 : Nat.primeCounting' 9946807 = 661326 :=
  W854.SingleRank18.point 254811 659525 W854.SingleRank18.boundary18 checked0_18.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9946823 : Nat.primeCounting' 9946823 = 661327 :=
  W854.SingleRank18.point 254819 659526 W854.SingleRank18.boundary18 checked0_18.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_20 : List (ℕ × ℕ) := [(56698,699941),(56707,699943),(190811,716537),(190819,716539)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_20 : PLift (W854.SingleRank18.Checked 5242880 692915 offsets0_20) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10599156 : Nat.primeCounting' 10599156 = 701742 :=
  W854.SingleRank18.point 56698 699941 W854.SingleRank18.boundary20 checked0_20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10599175 : Nat.primeCounting' 10599175 = 701744 :=
  W854.SingleRank18.point 56707 699943 W854.SingleRank18.boundary20 checked0_20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10867383 : Nat.primeCounting' 10867383 = 718338 :=
  W854.SingleRank18.point 190811 716537 W854.SingleRank18.boundary20 checked0_20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10867399 : Nat.primeCounting' 10867399 = 718340 :=
  W854.SingleRank18.point 190819 716539 W854.SingleRank18.boundary20 checked0_20.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_21 : List (ℕ × ℕ) := [(103971,738168),(103979,738169)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_21 : PLift (W854.SingleRank18.Checked 5505024 725327 offsets0_21) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11217990 : Nat.primeCounting' 11217990 = 739969 :=
  W854.SingleRank18.point 103971 738168 W854.SingleRank18.boundary21 checked0_21.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11218007 : Nat.primeCounting' 11218007 = 739970 :=
  W854.SingleRank18.point 103979 738169 W854.SingleRank18.boundary21 checked0_21.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_22 : List (ℕ × ℕ) := [(122627,772685),(122635,772686)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_22 : PLift (W854.SingleRank18.Checked 5767168 757600 offsets0_22) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11779591 : Nat.primeCounting' 11779591 = 774486 :=
  W854.SingleRank18.point 122627 772685 W854.SingleRank18.boundary22 checked0_22.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11779607 : Nat.primeCounting' 11779607 = 774487 :=
  W854.SingleRank18.point 122635 772686 W854.SingleRank18.boundary22 checked0_22.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_24 : List (ℕ × ℕ) := [(47515,827770),(47523,827773)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_24 : PLift (W854.SingleRank18.Checked 6291456 821948 offsets0_24) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12677943 : Nat.primeCounting' 12677943 = 829571 :=
  W854.SingleRank18.point 47515 827770 W854.SingleRank18.boundary24 checked0_24.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12677959 : Nat.primeCounting' 12677959 = 829574 :=
  W854.SingleRank18.point 47523 827773 W854.SingleRank18.boundary24 checked0_24.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_25 : List (ℕ × ℕ) := [(59909,861244),(59918,861247),(226051,881421),(226059,881424)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_25 : PLift (W854.SingleRank18.Checked 6553600 853931 offsets0_25) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13227019 : Nat.primeCounting' 13227019 = 863045 :=
  W854.SingleRank18.point 59909 861244 W854.SingleRank18.boundary25 checked0_25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13227037 : Nat.primeCounting' 13227037 = 863048 :=
  W854.SingleRank18.point 59918 861247 W854.SingleRank18.boundary25 checked0_25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13559303 : Nat.primeCounting' 13559303 = 883222 :=
  W854.SingleRank18.point 226051 881421 W854.SingleRank18.boundary25 checked0_25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13559319 : Nat.primeCounting' 13559319 = 883225 :=
  W854.SingleRank18.point 226059 881424 W854.SingleRank18.boundary25 checked0_25.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_27 : List (ℕ × ℕ) := [(16014,919672),(16023,919673),(130987,933702),(130995,933703)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_27 : PLift (W854.SingleRank18.Checked 7077888 917751 offsets0_27) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14187805 : Nat.primeCounting' 14187805 = 921473 :=
  W854.SingleRank18.point 16014 919672 W854.SingleRank18.boundary27 checked0_27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14187822 : Nat.primeCounting' 14187822 = 921474 :=
  W854.SingleRank18.point 16023 919673 W854.SingleRank18.boundary27 checked0_27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14417751 : Nat.primeCounting' 14417751 = 935503 :=
  W854.SingleRank18.point 130987 933702 W854.SingleRank18.boundary27 checked0_27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14417767 : Nat.primeCounting' 14417767 = 935504 :=
  W854.SingleRank18.point 130995 933703 W854.SingleRank18.boundary27 checked0_27.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_29 : List (ℕ × ℕ) := [(24931,984264),(24939,984265)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_29 : PLift (W854.SingleRank18.Checked 7602176 981228 offsets0_29) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15254215 : Nat.primeCounting' 15254215 = 986065 :=
  W854.SingleRank18.point 24931 984264 W854.SingleRank18.boundary29 checked0_29.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15254231 : Nat.primeCounting' 15254231 = 986066 :=
  W854.SingleRank18.point 24939 984265 W854.SingleRank18.boundary29 checked0_29.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q15254231
