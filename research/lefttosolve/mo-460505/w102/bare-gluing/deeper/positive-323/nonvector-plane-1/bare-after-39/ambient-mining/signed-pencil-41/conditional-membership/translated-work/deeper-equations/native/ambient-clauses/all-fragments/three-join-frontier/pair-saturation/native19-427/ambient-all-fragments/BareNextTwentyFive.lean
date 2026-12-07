import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- The original incidences and signed directions used by this finite certificate. -/
structure Initial {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (P : Nat → Plane) : Prop where
  inside_33_0 : I.member (P 33) 0
  inside_33_41 : I.member (P 33) 41
  inside_33_172 : I.member (P 33) 172
  inside_33_284 : I.member (P 33) 284
  inside_33_652 : I.member (P 33) 652
  inside_33_659 : I.member (P 33) 659
  outside_33_892 : ¬ I.member (P 33) 892
  outside_33_95 : ¬ I.member (P 33) 95
  outside_33_35 : ¬ I.member (P 33) 35
  inside_33_49 : I.member (P 33) 49
  outside_33_283 : ¬ I.member (P 33) 283
  outside_33_79 : ¬ I.member (P 33) 79
  outside_33_354 : ¬ I.member (P 33) 354
  outside_33_28 : ¬ I.member (P 33) 28
  outside_33_291 : ¬ I.member (P 33) 291
  inside_226_0 : I.member (P 226) 0
  inside_226_11 : I.member (P 226) 11
  inside_226_243 : I.member (P 226) 243
  inside_226_487 : I.member (P 226) 487
  outside_226_496 : ¬ I.member (P 226) 496
  inside_226_120 : I.member (P 226) 120
  outside_226_566 : ¬ I.member (P 226) 566
  inside_226_974 : I.member (P 226) 974
  outside_226_246 : ¬ I.member (P 226) 246
  outside_226_1217 : ¬ I.member (P 226) 1217
  outside_226_1539 : ¬ I.member (P 226) 1539
  inside_527_146 : I.member (P 527) 146
  inside_527_157 : I.member (P 527) 157
  outside_527_168 : ¬ I.member (P 527) 168
  inside_527_362 : I.member (P 527) 362
  inside_527_736 : I.member (P 527) 736
  inside_527_0 : I.member (P 527) 0
  inside_527_848 : I.member (P 527) 848
  outside_527_1980 : ¬ I.member (P 527) 1980
  outside_527_250 : ¬ I.member (P 527) 250
  inside_689_0 : I.member (P 689) 0
  inside_689_13 : I.member (P 689) 13
  inside_689_27 : I.member (P 689) 27
  inside_689_248 : I.member (P 689) 248
  outside_689_256 : ¬ I.member (P 689) 256
  inside_689_5 : I.member (P 689) 5
  outside_689_2096 : ¬ I.member (P 689) 2096
  inside_1305_0 : I.member (P 1305) 0
  inside_1305_5 : I.member (P 1305) 5
  inside_1305_27 : I.member (P 1305) 27
  inside_1305_242 : I.member (P 1305) 242
  outside_1305_1498 : ¬ I.member (P 1305) 1498
  inside_1305_1499 : I.member (P 1305) 1499
  inside_2347_0 : I.member (P 2347) 0
  inside_2347_5 : I.member (P 2347) 5
  inside_2347_755 : I.member (P 2347) 755
  outside_2347_1445 : ¬ I.member (P 2347) 1445
  inside_2347_2172 : I.member (P 2347) 2172
  inside_2608_0 : I.member (P 2608) 0
  outside_2608_9 : ¬ I.member (P 2608) 9
  inside_2608_10 : I.member (P 2608) 10
  inside_2608_82 : I.member (P 2608) 82
  inside_2608_1113 : I.member (P 2608) 1113
  inside_2608_1494 : I.member (P 2608) 1494
  outside_2608_1469 : ¬ I.member (P 2608) 1469
  inside_2782_0 : I.member (P 2782) 0
  inside_2782_364 : I.member (P 2782) 364
  outside_2782_729 : ¬ I.member (P 2782) 729
  inside_2782_801 : I.member (P 2782) 801
  inside_2782_888 : I.member (P 2782) 888
  inside_2782_1861 : I.member (P 2782) 1861
  signed_16 : D 16 = 377
  signed_33 : D 33 = 393
  signed_34 : D 34 = 32
  signed_137 : D 137 = 472
  signed_243 : D 243 = 254
  signed_283 : D 283 = 687
  signed_338 : D 338 = 472
  signed_356 : D 356 = 1102
  signed_932 : D 932 = 2049
  signed_1417 : D 1417 = 1856
  signed_1444 : D 1444 = 2049
  signed_1445 : D 1445 = 1788
  signed_336 : D 336 = 393
  signed_361 : D 361 = 377
  signed_362 : D 362 = 1095
  signed_737 : D 737 = 742
  signed_27 : D 27 = 32
  signed_47 : D 47 = 765
  signed_747 : D 747 = 742
  signed_1216 : D 1216 = 972
  signed_1455 : D 1455 = 1102
  signed_81 : D 81 = 810
  signed_298 : D 298 = 2049
  signed_355 : D 355 = 453
  signed_731 : D 731 = 972
  signed_749 : D 749 = 1102
  signed_1416 : D 1416 = 1842
  signed_1456 : D 1456 = 650
  signed_1457 : D 1457 = 1095
  signed_4 : D 4 = 734
  signed_45 : D 45 = 281
  signed_89 : D 89 = 112
  signed_730 : D 730 = 734
  signed_1421 : D 1421 = 1936
  signed_736 : D 736 = 1095
  signed_3 : D 3 = 1856
  signed_9 : D 9 = 1842
  signed_28 : D 28 = 108
  signed_29 : D 29 = 392
  signed_46 : D 46 = 1788
  signed_407 : D 407 = 687
  signed_354 : D 354 = 377
  signed_748 : D 748 = 765
  signed_1418 : D 1418 = 2108
  signed_1425 : D 1425 = 1842
  signed_1419 : D 1419 = 2098
  signed_83 : D 83 = 108
  signed_284 : D 284 = 453
  signed_893 : D 893 = 1055
  signed_1132 : D 1132 = 483
  signed_1426 : D 1426 = 1788
  signed_82 : D 82 = 92
  signed_88 : D 88 = 327
  signed_337 : D 337 = 392
  signed_405 : D 405 = 1055
  signed_808 : D 808 = 1621
  signed_282 : D 282 = 472
  signed_297 : D 297 = 999
  signed_1131 : D 1131 = 650
  signed_1217 : D 1217 = 1055
  signed_1443 : D 1443 = 349
  signed_17 : D 17 = 742
  signed_99 : D 99 = 92
  signed_251 : D 251 = 327
  signed_299 : D 299 = 281
  signed_735 : D 735 = 734
  signed_783 : D 783 = 999
  signed_931 : D 931 = 2098
  signed_1254 : D 1254 = 1925
  signed_729 : D 729 = 810
  signed_930 : D 930 = 1621
  signed_5 : D 5 = 32
  signed_15 : D 15 = 255
  signed_11 : D 11 = 254
  signed_249 : D 249 = 255
  signed_10 : D 10 = 92
  signed_87 : D 87 = 1936
  signed_785 : D 785 = 765
  signed_1133 : D 1133 = 349
  signed_1427 : D 1427 = 1925
  signed_809 : D 809 = 650
  signed_892 : D 892 = 483
  signed_136 : D 136 = 108
  signed_891 : D 891 = 810
  signed_365 : D 365 = 607

theorem not_93_531 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 93 ≠ 531 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 93 690 93 531 465 399 hypothesis (by decide)
  have step0 : I.member (P 33) 575 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 659 575 465 531 A.inside_33_284 sideA (by decide)).mp A.inside_33_659
  have step1 : I.member (P 33) 709 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 575 709 338 472 A.inside_33_172 A.signed_338 (by decide)).mp step0
  have step2 : I.member (P 33) 16 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 709 16 33 393 A.inside_33_652 A.signed_33 (by decide)).mp step1
  have step3 : I.member (P 33) 1455 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 709 0 1455 356 1102 step1 A.signed_356 (by decide)).mp A.inside_33_0
  have step4 : I.member (P 33) 14 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 41 14 34 32 step2 A.signed_34 (by decide)).mp A.inside_33_41
  have step5 : I.member (P 33) 361 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 0 361 16 377 step2 A.signed_16 (by decide)).mp A.inside_33_0
  have step6 : I.member (P 33) 943 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1455 14 943 1444 2049 step3 A.signed_1444 (by decide)).mp step4
  have step7 : I.member (P 33) 1449 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1455 41 1449 1417 1856 step3 A.signed_1417 (by decide)).mp A.inside_33_41
  have step8 : ¬ I.member (P 33) 890 :=
    fun hz => A.outside_33_892 ((NativeBinary.line_membership_iff I D C E (P 33) 1455 892 890 283 687 step3 A.signed_283 (by decide)).mpr hz)
  have step9 : I.member (P 33) 502 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 361 652 502 399 531 step5 sideB (by decide)).mp A.inside_33_652
  have step10 : ¬ I.member (P 33) 1189 :=
    fun hz => step8 ((NativeBinary.line_membership_iff I D C E (P 33) 943 890 1189 137 472 step6 A.signed_137 (by decide)).mpr hz)
  have step11 : I.member (P 33) 1406 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1449 16 1406 1445 1788 step7 A.signed_1445 (by decide)).mp step2
  have step12 : I.member (P 33) 510 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 502 16 510 243 254 step9 A.signed_243 (by decide)).mp step2
  exact step10 ((NativeBinary.line_membership_iff I D C E (P 33) 1406 510 1189 932 2049 step11 A.signed_932 (by decide)).mp step12)

theorem not_258_210 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 258 ≠ 210 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 258 690 258 210 432 399 hypothesis (by decide)
  have step0 : I.member (P 33) 361 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 652 361 258 210 A.inside_33_172 hypothesis (by decide)).mp A.inside_33_652
  have step1 : ¬ I.member (P 33) 575 :=
    fun hz => A.outside_33_95 ((NativeBinary.line_membership_iff I D C E (P 33) 284 95 575 432 210 A.inside_33_284 sideA (by decide)).mpr hz)
  have step2 : I.member (P 33) 16 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 361 16 361 377 A.inside_33_0 A.signed_361 (by decide)).mp step0
  have step3 : ¬ I.member (P 33) 709 :=
    fun hz => step1 ((NativeBinary.line_membership_iff I D C E (P 33) 172 575 709 338 472 A.inside_33_172 A.signed_338 (by decide)).mpr hz)
  exact step3 ((NativeBinary.line_membership_iff I D C E (P 33) 652 16 709 336 393 A.inside_33_652 A.signed_336 (by decide)).mp step2)

theorem not_258_992 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 258 ≠ 992 := by
  intro hypothesis
  have step0 : I.member (P 33) 1392 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 652 1392 258 992 A.inside_33_172 hypothesis (by decide)).mp A.inside_33_652
  have step1 : ¬ I.member (P 33) 766 :=
    fun hz => A.outside_33_35 ((NativeBinary.line_membership_iff I D C E (P 33) 284 35 766 258 992 A.inside_33_284 hypothesis (by decide)).mpr hz)
  have step2 : ¬ I.member (P 33) 46 :=
    fun hz => step1 ((NativeBinary.line_membership_iff I D C E (P 33) 41 766 46 737 742 A.inside_33_41 A.signed_737 (by decide)).mpr hz)
  exact step2 ((NativeBinary.line_membership_iff I D C E (P 33) 659 46 1392 362 1095 A.inside_33_659 A.signed_362 (by decide)).mpr step0)

theorem not_258_1328 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 258 ≠ 1328 := by
  intro hypothesis
  have step0 : I.member (P 33) 774 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 652 774 258 1328 A.inside_33_172 hypothesis (by decide)).mp A.inside_33_652
  have step1 : ¬ I.member (P 33) 1129 :=
    fun hz => A.outside_33_35 ((NativeBinary.line_membership_iff I D C E (P 33) 284 35 1129 258 1328 A.inside_33_284 hypothesis (by decide)).mpr hz)
  have step2 : I.member (P 33) 27 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 774 27 737 742 A.inside_33_49 A.signed_737 (by decide)).mp step0
  have step3 : ¬ I.member (P 33) 1083 :=
    fun hz => step1 ((NativeBinary.line_membership_iff I D C E (P 33) 659 1129 1083 1445 1788 A.inside_33_659 A.signed_1445 (by decide)).mpr hz)
  have step4 : ¬ I.member (P 33) 750 :=
    fun hz => step3 ((NativeBinary.line_membership_iff I D C E (P 33) 774 1083 750 336 393 step0 A.signed_336 (by decide)).mpr hz)
  have step5 : I.member (P 33) 5 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 27 0 5 27 32 step2 A.signed_27 (by decide)).mp A.inside_33_0
  exact step4 ((NativeBinary.line_membership_iff I D C E (P 33) 5 49 750 47 765 step5 A.signed_47 (by decide)).mp A.inside_33_49)

theorem not_258_1918 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 258 ≠ 1918 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 258 1696 258 1918 1103 854 hypothesis (by decide)
  have step0 : I.member (P 33) 2105 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 652 2105 258 1918 A.inside_33_172 hypothesis (by decide)).mp A.inside_33_652
  have step1 : I.member (P 33) 1749 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 2105 1749 1455 1102 A.inside_33_284 A.signed_1455 (by decide)).mp step0
  have step2 : I.member (P 33) 1508 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1749 49 1508 1216 972 step1 A.signed_1216 (by decide)).mp A.inside_33_49
  have step3 : ¬ I.member (P 33) 1500 :=
    fun hz => A.outside_33_892 ((NativeBinary.line_membership_iff I D C E (P 33) 1749 892 1500 1103 1918 step1 sideA (by decide)).mpr hz)
  exact step3 ((NativeBinary.line_membership_iff I D C E (P 33) 1508 41 1500 747 742 step2 A.signed_747 (by decide)).mp A.inside_33_41)

theorem not_258_2059 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 258 ≠ 2059 := by
  intro hypothesis
  have step0 : I.member (P 33) 1508 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 652 1508 258 2059 A.inside_33_172 hypothesis (by decide)).mp A.inside_33_652
  have step1 : I.member (P 33) 1500 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 1508 1500 747 742 A.inside_33_41 A.signed_747 (by decide)).mp step0
  have step2 : I.member (P 33) 1749 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1508 1749 731 972 A.inside_33_49 A.signed_731 (by decide)).mp step0
  have step3 : I.member (P 33) 1033 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 1749 1033 1456 650 A.inside_33_172 A.signed_1456 (by decide)).mp step2
  have step4 : I.member (P 33) 2105 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 1749 2105 749 1102 A.inside_33_284 A.signed_749 (by decide)).mp step2
  have step5 : I.member (P 33) 1114 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1500 1749 1114 258 2059 step1 hypothesis (by decide)).mp step2
  have step6 : I.member (P 33) 1762 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1033 1114 1762 81 810 step3 A.signed_81 (by decide)).mp step5
  have step7 : ¬ I.member (P 33) 1743 :=
    fun hz => A.outside_33_283 ((NativeBinary.line_membership_iff I D C E (P 33) 2105 283 1743 1457 1095 step4 A.signed_1457 (by decide)).mpr hz)
  have step8 : I.member (P 33) 378 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1114 659 378 1457 1095 step5 A.signed_1457 (by decide)).mp A.inside_33_659
  have step9 : I.member (P 33) 181 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1762 172 181 1416 1842 step6 A.signed_1416 (by decide)).mp A.inside_33_172
  have step10 : I.member (P 33) 479 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 378 652 479 355 453 step8 A.signed_355 (by decide)).mp A.inside_33_652
  exact step7 ((NativeBinary.line_membership_iff I D C E (P 33) 181 479 1743 298 2049 step9 A.signed_298 (by decide)).mp step10)

theorem not_332_1680 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 332 ≠ 1680 := by
  intro hypothesis
  have step0 : I.member (P 33) 1760 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 652 1760 332 1680 A.inside_33_0 hypothesis (by decide)).mp A.inside_33_652
  have step1 : I.member (P 33) 16 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 1760 16 1421 1936 A.inside_33_172 A.signed_1421 (by decide)).mp step0
  have step2 : I.member (P 33) 709 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 16 709 336 393 A.inside_33_652 A.signed_336 (by decide)).mp step1
  have step3 : I.member (P 33) 1764 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 16 1764 332 1680 A.inside_33_659 hypothesis (by decide)).mp step1
  have step4 : I.member (P 33) 2037 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1760 1764 2037 16 377 step0 A.signed_16 (by decide)).mp step3
  have step5 : I.member (P 33) 14 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 41 14 34 32 step1 A.signed_34 (by decide)).mp A.inside_33_41
  have step6 : I.member (P 33) 361 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 0 361 16 377 step1 A.signed_16 (by decide)).mp A.inside_33_0
  have step7 : ¬ I.member (P 33) 312 :=
    fun hz => A.outside_33_79 ((NativeBinary.line_membership_iff I D C E (P 33) 16 79 312 45 281 step1 A.signed_45 (by decide)).mpr hz)
  have step8 : I.member (P 33) 1455 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 709 0 1455 356 1102 step2 A.signed_356 (by decide)).mp A.inside_33_0
  have step9 : I.member (P 33) 943 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 14 1455 943 1444 2049 step5 A.signed_1444 (by decide)).mp step8
  have step10 : I.member (P 33) 307 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 361 284 307 89 112 step6 A.signed_89 (by decide)).mp A.inside_33_284
  have step11 : I.member (P 33) 1313 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 943 2037 1313 1457 1095 step9 A.signed_1457 (by decide)).mp step4
  have step12 : ¬ I.member (P 33) 1042 :=
    fun hz => step7 ((NativeBinary.line_membership_iff I D C E (P 33) 307 312 1042 4 734 step10 A.signed_4 (by decide)).mpr hz)
  have step13 : I.member (P 33) 1768 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 307 1764 1768 730 734 step10 A.signed_730 (by decide)).mp step3
  have step14 : I.member (P 33) 1038 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1313 1760 1038 1455 1102 step11 A.signed_1455 (by decide)).mp step0
  exact step12 ((NativeBinary.line_membership_iff I D C E (P 33) 1768 1038 1042 730 734 step13 A.signed_730 (by decide)).mp step14)

theorem not_343_2048 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 343 ≠ 2048 := by
  intro hypothesis
  have step0 : I.member (P 33) 1632 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 659 1632 343 2048 A.inside_33_0 hypothesis (by decide)).mp A.inside_33_659
  have step1 : ¬ I.member (P 33) 1743 :=
    fun hz => A.outside_33_354 ((NativeBinary.line_membership_iff I D C E (P 33) 41 354 1743 343 2048 A.inside_33_41 hypothesis (by decide)).mpr hz)
  have step2 : I.member (P 33) 1751 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 1632 1751 736 1095 A.inside_33_172 A.signed_736 (by decide)).mp step0
  exact step1 ((NativeBinary.line_membership_iff I D C E (P 33) 284 1743 1751 737 742 A.inside_33_284 A.signed_737 (by decide)).mpr step2)

theorem not_465_950 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 465 ≠ 950 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 465 1223 465 950 1082 1223 hypothesis (by decide)
  have step0 : I.member (P 33) 766 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 659 766 465 950 A.inside_33_284 hypothesis (by decide)).mp A.inside_33_659
  have step1 : I.member (P 33) 46 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 766 46 737 742 A.inside_33_41 A.signed_737 (by decide)).mp step0
  have step2 : I.member (P 33) 1797 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 46 1797 3 1856 A.inside_33_49 A.signed_3 (by decide)).mp step1
  have step3 : I.member (P 33) 1392 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 46 1392 362 1095 A.inside_33_659 A.signed_362 (by decide)).mp step1
  have step4 : ¬ I.member (P 33) 1798 :=
    fun hz => A.outside_33_28 ((NativeBinary.line_membership_iff I D C E (P 33) 46 28 1798 9 1842 step1 A.signed_9 (by decide)).mpr hz)
  have step5 : I.member (P 33) 1853 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 46 0 1853 46 1788 step1 A.signed_46 (by decide)).mp A.inside_33_0
  have step6 : I.member (P 33) 1933 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1797 1853 1933 28 108 step2 A.signed_28 (by decide)).mp step5
  have step7 : I.member (P 33) 394 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1392 172 394 1223 950 step3 sideB (by decide)).mp A.inside_33_172
  have step8 : I.member (P 33) 2094 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1853 394 2094 731 972 step5 A.signed_731 (by decide)).mp step7
  have step9 : ¬ I.member (P 33) 2126 :=
    fun hz => step4 ((NativeBinary.line_membership_iff I D C E (P 33) 1853 1798 2126 29 392 step5 A.signed_29 (by decide)).mpr hz)
  exact step9 ((NativeBinary.line_membership_iff I D C E (P 33) 1933 2094 2126 407 687 step6 A.signed_407 (by decide)).mp step8)

theorem not_465_1573 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 465 ≠ 1573 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 465 2161 465 1573 1223 1082 hypothesis (by decide)
  have step0 : I.member (P 33) 1632 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 659 1632 465 1573 A.inside_33_284 hypothesis (by decide)).mp A.inside_33_659
  have step1 : I.member (P 33) 1751 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 1632 1751 736 1095 A.inside_33_172 A.signed_736 (by decide)).mp step0
  have step2 : I.member (P 33) 1743 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 1751 1743 747 742 A.inside_33_284 A.signed_747 (by decide)).mp step1
  have step3 : I.member (P 33) 1628 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1632 1743 1628 354 377 step0 A.signed_354 (by decide)).mp step2
  have step4 : ¬ I.member (P 33) 1752 :=
    fun hz => A.outside_33_291 ((NativeBinary.line_membership_iff I D C E (P 33) 1751 291 1752 730 734 step1 A.signed_730 (by decide)).mpr hz)
  have step5 : I.member (P 33) 638 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1743 41 638 1223 1573 step2 sideA (by decide)).mp A.inside_33_41
  have step6 : I.member (P 33) 277 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1628 652 277 1223 1573 step3 sideA (by decide)).mp A.inside_33_652
  have step7 : I.member (P 33) 1357 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 638 172 1357 356 1102 step5 A.signed_356 (by decide)).mp A.inside_33_172
  have step8 : I.member (P 33) 1763 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 277 1743 1763 748 765 step6 A.signed_748 (by decide)).mp step2
  have step9 : I.member (P 33) 578 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1357 1751 578 1456 650 step7 A.signed_1456 (by decide)).mp step1
  have step10 : I.member (P 33) 293 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1763 172 293 1418 2108 step8 A.signed_1418 (by decide)).mp A.inside_33_172
  have step11 : I.member (P 33) 1307 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 578 659 1307 81 810 step9 A.signed_81 (by decide)).mp A.inside_33_659
  have step12 : ¬ I.member (P 33) 1733 :=
    fun hz => step4 ((NativeBinary.line_membership_iff I D C E (P 33) 293 1752 1733 737 742 step10 A.signed_737 (by decide)).mpr hz)
  exact step12 ((NativeBinary.line_membership_iff I D C E (P 33) 1307 1733 1751 1425 1842 step11 A.signed_1425 (by decide)).mpr step1)

theorem not_253_1429 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 253 ≠ 1429 := by
  intro hypothesis
  have step0 : I.member (P 226) 934 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 11 487 934 253 1429 A.inside_226_11 hypothesis (by decide)).mp A.inside_226_487
  have step1 : ¬ I.member (P 226) 1419 :=
    fun hz => A.outside_226_496 ((NativeBinary.line_membership_iff I D C E (P 226) 243 496 1419 253 1429 A.inside_226_243 hypothesis (by decide)).mpr hz)
  have step2 : ¬ I.member (P 226) 931 :=
    fun hz => step1 ((NativeBinary.line_membership_iff I D C E (P 226) 0 1419 931 1419 2098 A.inside_226_0 A.signed_1419 (by decide)).mpr hz)
  exact step2 ((NativeBinary.line_membership_iff I D C E (P 226) 243 931 934 1417 1856 A.inside_226_243 A.signed_1417 (by decide)).mpr step0)

theorem not_253_1913 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 253 ≠ 1913 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 253 1660 253 1913 1113 890 hypothesis (by decide)
  have step0 : I.member (P 226) 2147 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 11 487 2147 253 1913 A.inside_226_11 hypothesis (by decide)).mp A.inside_226_487
  have step1 : I.member (P 226) 1255 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 0 2147 1255 1132 483 A.inside_226_0 A.signed_1132 (by decide)).mp step0
  have step2 : I.member (P 226) 1143 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 974 1255 1143 284 453 A.inside_226_974 A.signed_284 (by decide)).mp step1
  have step3 : ¬ I.member (P 226) 1162 :=
    fun hz => A.outside_226_566 ((NativeBinary.line_membership_iff I D C E (P 226) 1143 566 1162 1426 1788 step2 A.signed_1426 (by decide)).mpr hz)
  have step4 : I.member (P 226) 893 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 1143 120 893 1113 1913 step2 sideA (by decide)).mp A.inside_226_120
  have step5 : I.member (P 226) 405 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 893 0 405 893 1055 step4 A.signed_893 (by decide)).mp A.inside_226_0
  have step6 : I.member (P 226) 1134 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 405 243 1134 81 810 step5 A.signed_81 (by decide)).mp A.inside_226_243
  exact step3 ((NativeBinary.line_membership_iff I D C E (P 226) 1134 974 1162 83 108 step6 A.signed_83 (by decide)).mp A.inside_226_974)

theorem not_441_773 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 441 ≠ 773 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 441 1304 441 773 1214 1304 hypothesis (by decide)
  have step0 : I.member (P 226) 651 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 120 974 651 1214 773 A.inside_226_120 sideA (by decide)).mp A.inside_226_974
  have step1 : I.member (P 226) 164 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 487 651 164 88 327 A.inside_226_487 A.signed_88 (by decide)).mp step0
  have step2 : ¬ I.member (P 226) 1139 :=
    fun hz => A.outside_226_246 ((NativeBinary.line_membership_iff I D C E (P 226) 651 246 1139 405 1055 step0 A.signed_405 (by decide)).mpr hz)
  have step3 : I.member (P 226) 171 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 164 0 171 82 92 step1 A.signed_82 (by decide)).mp A.inside_226_0
  have step4 : I.member (P 226) 199 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 171 11 199 83 108 step3 A.signed_83 (by decide)).mp A.inside_226_11
  have step5 : I.member (P 226) 362 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 199 120 362 88 327 step4 A.signed_88 (by decide)).mp A.inside_226_120
  have step6 : I.member (P 226) 1059 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 199 487 1059 441 773 step4 hypothesis (by decide)).mp A.inside_226_487
  have step7 : I.member (P 226) 736 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 362 0 736 362 1095 step5 A.signed_362 (by decide)).mp A.inside_226_0
  have step8 : I.member (P 226) 1049 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 362 1059 1049 808 1621 step5 A.signed_808 (by decide)).mp step6
  have step9 : I.member (P 226) 1222 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 362 164 1222 441 773 step5 hypothesis (by decide)).mp step1
  have step10 : I.member (P 226) 1230 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 736 1222 1230 243 254 step7 A.signed_243 (by decide)).mp step9
  have step11 : I.member (P 226) 1191 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 1049 1222 1191 284 453 step8 A.signed_284 (by decide)).mp step9
  exact step2 ((NativeBinary.line_membership_iff I D C E (P 226) 1230 1139 1191 337 392 step10 A.signed_337 (by decide)).mpr step11)

theorem not_974_158 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 974 ≠ 158 := by
  intro hypothesis
  have step0 : I.member (P 226) 2100 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 0 974 2100 974 158 A.inside_226_0 hypothesis (by decide)).mp A.inside_226_974
  have step1 : ¬ I.member (P 226) 1614 :=
    fun hz => A.outside_226_1217 ((NativeBinary.line_membership_iff I D C E (P 226) 243 1217 1614 974 158 A.inside_226_243 hypothesis (by decide)).mpr hz)
  have step2 : I.member (P 226) 493 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 243 2100 493 1419 2098 A.inside_226_243 A.signed_1419 (by decide)).mp step0
  exact step1 ((NativeBinary.line_membership_iff I D C E (P 226) 487 493 1614 3 1856 A.inside_226_487 A.signed_3 (by decide)).mp step2)

theorem not_1134_80 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 1134 ≠ 80 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 1134 2105 1134 80 1214 1174 hypothesis (by decide)
  have step0 : I.member (P 226) 2145 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 120 974 2145 1214 80 A.inside_226_120 sideA (by decide)).mp A.inside_226_974
  have step1 : ¬ I.member (P 226) 1457 :=
    fun hz => A.outside_226_1539 ((NativeBinary.line_membership_iff I D C E (P 226) 243 1539 1457 1134 80 A.inside_226_243 hypothesis (by decide)).mpr hz)
  have step2 : I.member (P 226) 809 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 0 2145 809 1131 650 A.inside_226_0 A.signed_1131 (by decide)).mp step0
  have step3 : I.member (P 226) 1240 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 120 809 1240 932 2049 A.inside_226_120 A.signed_932 (by decide)).mp step2
  have step4 : I.member (P 226) 915 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 974 809 915 282 472 A.inside_226_974 A.signed_282 (by decide)).mp step2
  have step5 : ¬ I.member (P 226) 2027 :=
    fun hz => step1 ((NativeBinary.line_membership_iff I D C E (P 226) 2145 1457 2027 808 1621 step0 A.signed_808 (by decide)).mpr hz)
  have step6 : I.member (P 226) 758 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 1240 915 758 407 687 step3 A.signed_407 (by decide)).mp step4
  have step7 : I.member (P 226) 1460 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 758 974 1460 297 999 step6 A.signed_297 (by decide)).mp A.inside_226_974
  exact step5 ((NativeBinary.line_membership_iff I D C E (P 226) 1460 487 2027 1217 1055 step7 A.signed_1217 (by decide)).mp A.inside_226_487)

theorem not_14_1644 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 14 ≠ 1644 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 14 1633 14 1644 811 836 hypothesis (by decide)
  have step0 : I.member (P 527) 1533 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 146 157 1533 14 1644 A.inside_527_146 hypothesis (by decide)).mp A.inside_527_157
  have step1 : ¬ I.member (P 527) 752 :=
    fun hz => A.outside_527_168 ((NativeBinary.line_membership_iff I D C E (P 527) 736 168 752 811 1644 A.inside_527_736 sideA (by decide)).mpr hz)
  exact step1 ((NativeBinary.line_membership_iff I D C E (P 527) 362 752 1533 1443 349 A.inside_527_362 A.signed_1443 (by decide)).mpr step0)

theorem not_14_1677 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 14 ≠ 1677 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 14 1693 14 1677 859 848 hypothesis (by decide)
  have step0 : I.member (P 527) 859 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 0 848 859 848 1677 A.inside_527_0 sideB (by decide)).mp A.inside_527_848
  have step1 : I.member (P 527) 1485 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 146 157 1485 14 1677 A.inside_527_146 hypothesis (by decide)).mp A.inside_527_157
  have step2 : I.member (P 527) 1701 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 0 1485 1701 783 999 A.inside_527_0 A.signed_783 (by decide)).mp step1
  have step3 : I.member (P 527) 373 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 157 859 373 783 999 A.inside_527_157 A.signed_783 (by decide)).mp step0
  have step4 : I.member (P 527) 1520 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 736 373 1520 1443 349 A.inside_527_736 A.signed_1443 (by decide)).mp step3
  have step5 : I.member (P 527) 1999 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 859 1520 1999 931 2098 step0 A.signed_931 (by decide)).mp step4
  have step6 : I.member (P 527) 1981 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 1485 1999 1981 299 281 step1 A.signed_299 (by decide)).mp step5
  have step7 : I.member (P 527) 1349 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 1701 1999 1349 298 2049 step2 A.signed_298 (by decide)).mp step5
  have step8 : I.member (P 527) 2151 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 1981 736 2151 1254 1925 step6 A.signed_1254 (by decide)).mp A.inside_527_736
  have step9 : I.member (P 527) 1425 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 1349 859 1425 251 327 step7 A.signed_251 (by decide)).mp step0
  have step10 : I.member (P 527) 1424 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 2151 1425 1424 735 734 step8 A.signed_735 (by decide)).mp step9
  have step11 : ¬ I.member (P 527) 2144 :=
    fun hz => A.outside_527_1980 ((NativeBinary.line_membership_iff I D C E (P 527) 2151 1980 2144 99 92 step8 A.signed_99 (by decide)).mpr hz)
  have step12 : I.member (P 527) 1416 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 1425 0 1416 1425 1842 step9 A.signed_1425 (by decide)).mp A.inside_527_0
  exact step11 ((NativeBinary.line_membership_iff I D C E (P 527) 1424 1416 2144 17 742 step10 A.signed_17 (by decide)).mp step12)

theorem not_157_1476 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 157 ≠ 1476 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 157 1655 157 1476 944 868 hypothesis (by decide)
  have step0 : I.member (P 527) 1655 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 0 157 1655 157 1476 A.inside_527_0 hypothesis (by decide)).mp A.inside_527_157
  have step1 : I.member (P 527) 930 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 146 736 930 944 1476 A.inside_527_146 sideA (by decide)).mp A.inside_527_736
  have step2 : I.member (P 527) 808 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 0 930 808 930 1621 A.inside_527_0 A.signed_930 (by decide)).mp step1
  have step3 : I.member (P 527) 183 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 146 1655 183 930 1621 A.inside_527_146 A.signed_930 (by decide)).mp step0
  have step4 : I.member (P 527) 886 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 362 808 886 1421 1936 A.inside_527_362 A.signed_1421 (by decide)).mp step2
  have step5 : ¬ I.member (P 527) 238 :=
    fun hz => A.outside_527_250 ((NativeBinary.line_membership_iff I D C E (P 527) 183 250 238 337 392 step3 A.signed_337 (by decide)).mpr hz)
  exact step5 ((NativeBinary.line_membership_iff I D C E (P 527) 886 157 238 729 810 step4 A.signed_729 (by decide)).mp A.inside_527_157)

theorem not_13_587 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 13 ≠ 587 := by
  intro hypothesis
  have step0 : I.member (P 689) 583 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 0 13 583 13 587 A.inside_689_0 hypothesis (by decide)).mp A.inside_689_13
  have step1 : I.member (P 689) 382 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 248 583 382 338 472 A.inside_689_248 A.signed_338 (by decide)).mp step0
  have step2 : I.member (P 689) 128 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 382 27 128 355 453 step1 A.signed_355 (by decide)).mp A.inside_689_27
  have step3 : I.member (P 689) 15 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 128 583 15 283 687 step2 A.signed_283 (by decide)).mp step0
  have step4 : I.member (P 689) 249 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 15 0 249 15 255 step3 A.signed_15 (by decide)).mp A.inside_689_0
  have step5 : I.member (P 689) 40 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 15 13 40 5 32 step3 A.signed_5 (by decide)).mp A.inside_689_13
  have step6 : ¬ I.member (P 689) 610 :=
    fun hz => A.outside_689_256 ((NativeBinary.line_membership_iff I D C E (P 689) 249 256 610 16 377 step4 A.signed_16 (by decide)).mpr hz)
  exact step6 ((NativeBinary.line_membership_iff I D C E (P 689) 40 27 610 13 587 step5 hypothesis (by decide)).mp A.inside_689_27)

theorem not_13_986 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 13 ≠ 986 := by
  intro hypothesis
  have step0 : I.member (P 689) 973 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 0 13 973 13 986 A.inside_689_0 hypothesis (by decide)).mp A.inside_689_13
  have step1 : I.member (P 689) 253 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 248 973 253 737 742 A.inside_689_248 A.signed_737 (by decide)).mp step0
  have step2 : I.member (P 689) 19 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 253 13 19 249 255 step1 A.signed_249 (by decide)).mp A.inside_689_13
  have step3 : I.member (P 689) 262 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 19 0 262 11 254 step2 A.signed_11 (by decide)).mp A.inside_689_0
  have step4 : I.member (P 689) 992 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 19 5 992 13 986 step2 hypothesis (by decide)).mp A.inside_689_5
  have step5 : I.member (P 689) 266 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 262 992 266 730 734 step3 A.signed_730 (by decide)).mp step4
  have step6 : I.member (P 689) 1235 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 262 248 1235 13 986 step3 hypothesis (by decide)).mp A.inside_689_248
  have step7 : ¬ I.member (P 689) 504 :=
    fun hz => A.outside_689_2096 ((NativeBinary.line_membership_iff I D C E (P 689) 266 2096 504 1419 2098 step5 A.signed_1419 (by decide)).mpr hz)
  exact step7 ((NativeBinary.line_membership_iff I D C E (P 689) 1235 19 504 1216 972 step6 A.signed_1216 (by decide)).mp step2)

theorem not_148_929 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 148 ≠ 929 := by
  intro hypothesis
  have step0 : I.member (P 1305) 777 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 27 242 777 148 929 A.inside_1305_27 hypothesis (by decide)).mp A.inside_1305_242
  have step1 : I.member (P 1305) 1133 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1499 777 1133 749 1102 A.inside_1305_1499 A.signed_749 (by decide)).mp step0
  have step2 : I.member (P 1305) 1487 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1133 0 1487 1133 349 step1 A.signed_1133 (by decide)).mp A.inside_1305_0
  have step3 : I.member (P 1305) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1487 27 1488 730 734 step2 A.signed_730 (by decide)).mp A.inside_1305_27
  have step4 : I.member (P 1305) 1471 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1488 5 1471 785 765 step3 A.signed_785 (by decide)).mp A.inside_1305_5
  have step5 : ¬ I.member (P 1305) 1570 :=
    fun hz => A.outside_1305_1498 ((NativeBinary.line_membership_iff I D C E (P 1305) 1488 1498 1570 10 92 step3 A.signed_10 (by decide)).mpr hz)
  have step6 : I.member (P 1305) 1731 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1488 1499 1731 11 254 step3 A.signed_11 (by decide)).mp A.inside_1305_1499
  have step7 : I.member (P 1305) 1551 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1471 1499 1551 28 108 step4 A.signed_28 (by decide)).mp A.inside_1305_1499
  have step8 : ¬ I.member (P 1305) 1853 :=
    fun hz => step5 ((NativeBinary.line_membership_iff I D C E (P 1305) 1731 1570 1853 407 687 step6 A.signed_407 (by decide)).mpr hz)
  have step9 : I.member (P 1305) 69 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1731 242 69 1427 1925 step6 A.signed_1427 (by decide)).mp A.inside_1305_242
  have step10 : I.member (P 1305) 87 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1551 1487 87 148 929 step7 hypothesis (by decide)).mp step2
  have step11 : I.member (P 1305) 1858 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 87 0 1858 87 1936 step10 A.signed_87 (by decide)).mp A.inside_1305_0
  have step12 : I.member (P 1305) 36 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1858 1499 36 362 1095 step11 A.signed_362 (by decide)).mp A.inside_1305_1499
  have step13 : I.member (P 1305) 1111 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 1858 1133 1111 737 742 step11 A.signed_737 (by decide)).mp step1
  have step14 : ¬ I.member (P 1305) 391 :=
    fun hz => step8 ((NativeBinary.line_membership_iff I D C E (P 1305) 1858 1853 391 17 742 step11 A.signed_17 (by decide)).mpr hz)
  have step15 : I.member (P 1305) 396 :=
    (NativeBinary.line_membership_iff I D C E (P 1305) 36 69 396 33 393 step12 A.signed_33 (by decide)).mp step9
  have step16 : ¬ I.member (P 1305) 386 :=
    fun hz => step14 ((NativeBinary.line_membership_iff I D C E (P 1305) 1111 391 386 747 742 step13 A.signed_747 (by decide)).mpr hz)
  exact step16 ((NativeBinary.line_membership_iff I D C E (P 1305) 396 386 1133 17 742 step15 A.signed_17 (by decide)).mpr step1)

theorem not_755_724 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 755 ≠ 724 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 755 2168 755 724 1440 1084 hypothesis (by decide)
  have step0 : I.member (P 2347) 2168 :=
    (NativeBinary.line_membership_iff I D C E (P 2347) 0 755 2168 755 724 A.inside_2347_0 hypothesis (by decide)).mp A.inside_2347_755
  have step1 : ¬ I.member (P 2347) 1473 :=
    fun hz => A.outside_2347_1445 ((NativeBinary.line_membership_iff I D C E (P 2347) 5 1445 1473 1440 724 A.inside_2347_5 sideA (by decide)).mpr hz)
  exact step1 ((NativeBinary.line_membership_iff I D C E (P 2347) 2172 1473 2168 354 377 A.inside_2347_2172 A.signed_354 (by decide)).mpr step0)

theorem not_106_1198 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 106 ≠ 1198 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 106 1128 106 1198 1034 1128 hypothesis (by decide)
  have step0 : I.member (P 2608) 12 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 82 1113 12 1034 1198 A.inside_2608_82 sideA (by decide)).mp A.inside_2608_1113
  have step1 : I.member (P 2608) 37 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 10 12 37 5 32 A.inside_2608_10 A.signed_5 (by decide)).mp step0
  have step2 : I.member (P 2608) 1498 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1494 37 1498 730 734 A.inside_2608_1494 A.signed_730 (by decide)).mp step1
  have step3 : I.member (P 2608) 1481 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 12 1498 1481 785 765 step0 A.signed_785 (by decide)).mp step2
  have step4 : ¬ I.member (P 2608) 1844 :=
    fun hz => A.outside_2608_9 ((NativeBinary.line_membership_iff I D C E (P 2608) 12 9 1844 3 1856 step0 A.signed_3 (by decide)).mpr hz)
  have step5 : ¬ I.member (P 2608) 18 :=
    fun hz => step4 ((NativeBinary.line_membership_iff I D C E (P 2608) 37 1844 18 1445 1788 step1 A.signed_1445 (by decide)).mpr hz)
  have step6 : I.member (P 2608) 1456 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1498 0 1456 809 650 step2 A.signed_809 (by decide)).mp A.inside_2608_0
  have step7 : I.member (P 2608) 944 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1456 12 944 1444 2049 step6 A.signed_1444 (by decide)).mp step0
  have step8 : I.member (P 2608) 968 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1456 37 968 1419 2098 step6 A.signed_1419 (by decide)).mp step1
  have step9 : I.member (P 2608) 1034 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 944 968 1034 33 393 step7 A.signed_33 (by decide)).mp step8
  have step10 : I.member (P 2608) 1041 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1034 1113 1041 82 92 step9 A.signed_82 (by decide)).mp A.inside_2608_1113
  have step11 : I.member (P 2608) 183 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1041 10 183 1034 1198 step10 sideA (by decide)).mp A.inside_2608_10
  have step12 : ¬ I.member (P 2608) 1771 :=
    fun hz => step5 ((NativeBinary.line_membership_iff I D C E (P 2608) 183 18 1771 87 1936 step11 A.signed_87 (by decide)).mpr hz)
  have step13 : I.member (P 2608) 1036 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 183 1481 1036 892 483 step11 A.signed_892 (by decide)).mp step3
  exact step12 ((NativeBinary.line_membership_iff I D C E (P 2608) 1036 1041 1771 4 734 step13 A.signed_4 (by decide)).mp step10)

theorem not_153_1151 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 153 ≠ 1151 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 153 1106 153 1151 1034 1106 hypothesis (by decide)
  have step0 : I.member (P 2608) 37 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 82 1113 37 1034 1151 A.inside_2608_82 sideA (by decide)).mp A.inside_2608_1113
  have step1 : I.member (P 2608) 12 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 10 37 12 27 32 A.inside_2608_10 A.signed_27 (by decide)).mp step0
  have step2 : I.member (P 2608) 1498 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1494 37 1498 730 734 A.inside_2608_1494 A.signed_730 (by decide)).mp step0
  have step3 : I.member (P 2608) 1456 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1498 0 1456 809 650 step2 A.signed_809 (by decide)).mp A.inside_2608_0
  have step4 : I.member (P 2608) 944 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1456 12 944 1444 2049 step3 A.signed_1444 (by decide)).mp step1
  have step5 : I.member (P 2608) 968 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1456 37 968 1419 2098 step3 A.signed_1419 (by decide)).mp step0
  have step6 : I.member (P 2608) 1034 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 944 968 1034 33 393 step4 A.signed_33 (by decide)).mp step5
  have step7 : ¬ I.member (P 2608) 1639 :=
    fun hz => A.outside_2608_1469 ((NativeBinary.line_membership_iff I D C E (P 2608) 1034 1469 1639 1254 1925 step6 A.signed_1254 (by decide)).mpr hz)
  have step8 : I.member (P 2608) 198 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1034 0 198 1034 1151 step6 sideA (by decide)).mp A.inside_2608_0
  have step9 : I.member (P 2608) 173 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 198 10 173 136 108 step8 A.signed_136 (by decide)).mp A.inside_2608_10
  have step10 : I.member (P 2608) 1656 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 198 1494 1656 891 810 step8 A.signed_891 (by decide)).mp A.inside_2608_1494
  exact step7 ((NativeBinary.line_membership_iff I D C E (P 2608) 173 1639 1656 748 765 step9 A.signed_748 (by decide)).mpr step10)

theorem not_801_560 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 801 ≠ 560 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 801 1946 801 560 1253 973 hypothesis (by decide)
  have step0 : I.member (P 2782) 1946 :=
    (NativeBinary.line_membership_iff I D C E (P 2782) 0 801 1946 801 560 A.inside_2782_0 hypothesis (by decide)).mp A.inside_2782_801
  have step1 : I.member (P 2782) 367 :=
    (NativeBinary.line_membership_iff I D C E (P 2782) 888 1861 367 973 560 A.inside_2782_888 sideB (by decide)).mp A.inside_2782_1861
  have step2 : I.member (P 2782) 2106 :=
    (NativeBinary.line_membership_iff I D C E (P 2782) 364 367 2106 3 1856 A.inside_2782_364 A.signed_3 (by decide)).mp step1
  have step3 : I.member (P 2782) 1578 :=
    (NativeBinary.line_membership_iff I D C E (P 2782) 888 1946 1578 1418 2108 A.inside_2782_888 A.signed_1418 (by decide)).mp step0
  have step4 : I.member (P 2782) 1742 :=
    (NativeBinary.line_membership_iff I D C E (P 2782) 1861 1578 1742 283 687 A.inside_2782_1861 A.signed_283 (by decide)).mp step3
  have step5 : I.member (P 2782) 2103 :=
    (NativeBinary.line_membership_iff I D C E (P 2782) 1861 2106 2103 365 607 A.inside_2782_1861 A.signed_365 (by decide)).mp step2
  have step6 : ¬ I.member (P 2782) 1296 :=
    fun hz => A.outside_2782_729 ((NativeBinary.line_membership_iff I D C E (P 2782) 1946 729 1296 1217 1055 step0 A.signed_1217 (by decide)).mpr hz)
  exact step6 ((NativeBinary.line_membership_iff I D C E (P 2782) 1742 1296 2103 1418 2108 step4 A.signed_1418 (by decide)).mpr step5)

end PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive

#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_93_531
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_258_210
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_258_992
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_258_1328
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_258_1918
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_258_2059
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_332_1680
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_343_2048
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_465_950
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_465_1573
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_253_1429
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_253_1913
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_441_773
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_974_158
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_1134_80
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_14_1644
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_14_1677
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_157_1476
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_13_587
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_13_986
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_148_929
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_755_724
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_106_1198
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_153_1151
#print axioms PlaneTranslateCertificate.JunctionFamily.BareNextTwentyFive.not_801_560
