import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- The bare marked incidences and signed directions invoked by the twenty-two derivations. -/
structure Initial {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (P : Nat → Plane) : Prop where
  inside_33_0 : I.member (P 33) 0
  inside_33_41 : I.member (P 33) 41
  inside_33_49 : I.member (P 33) 49
  outside_33_83 : ¬ I.member (P 33) 83
  inside_33_172 : I.member (P 33) 172
  inside_33_284 : I.member (P 33) 284
  inside_33_652 : I.member (P 33) 652
  outside_33_269 : ¬ I.member (P 33) 269
  inside_33_659 : I.member (P 33) 659
  outside_33_649 : ¬ I.member (P 33) 649
  outside_33_1459 : ¬ I.member (P 33) 1459
  outside_33_658 : ¬ I.member (P 33) 658
  outside_33_1805 : ¬ I.member (P 33) 1805
  outside_33_1780 : ¬ I.member (P 33) 1780
  outside_33_354 : ¬ I.member (P 33) 354
  outside_33_940 : ¬ I.member (P 33) 940
  outside_33_1255 : ¬ I.member (P 33) 1255
  inside_578_0 : I.member (P 578) 0
  inside_578_16 : I.member (P 578) 16
  outside_578_354 : ¬ I.member (P 578) 354
  inside_578_361 : I.member (P 578) 361
  inside_578_786 : I.member (P 578) 786
  inside_578_886 : I.member (P 578) 886
  inside_578_2152 : I.member (P 578) 2152
  outside_578_1423 : ¬ I.member (P 578) 1423
  outside_578_1980 : ¬ I.member (P 578) 1980
  outside_578_1449 : ¬ I.member (P 578) 1449
  outside_578_1404 : ¬ I.member (P 578) 1404
  inside_226_11 : I.member (P 226) 11
  inside_226_243 : I.member (P 226) 243
  outside_226_373 : ¬ I.member (P 226) 373
  inside_226_487 : I.member (P 226) 487
  inside_226_974 : I.member (P 226) 974
  inside_226_0 : I.member (P 226) 0
  inside_226_120 : I.member (P 226) 120
  outside_226_851 : ¬ I.member (P 226) 851
  outside_226_508 : ¬ I.member (P 226) 508
  outside_527_119 : ¬ I.member (P 527) 119
  inside_527_146 : I.member (P 527) 146
  inside_527_157 : I.member (P 527) 157
  inside_527_362 : I.member (P 527) 362
  inside_527_736 : I.member (P 527) 736
  inside_689_0 : I.member (P 689) 0
  inside_689_5 : I.member (P 689) 5
  inside_689_13 : I.member (P 689) 13
  inside_689_27 : I.member (P 689) 27
  outside_689_1842 : ¬ I.member (P 689) 1842
  inside_689_248 : I.member (P 689) 248
  outside_689_366 : ¬ I.member (P 689) 366
  inside_2608_0 : I.member (P 2608) 0
  outside_2608_9 : ¬ I.member (P 2608) 9
  inside_2608_10 : I.member (P 2608) 10
  inside_2608_82 : I.member (P 2608) 82
  inside_2608_1113 : I.member (P 2608) 1113
  inside_2608_1494 : I.member (P 2608) 1494
  signed_15 : D 15 = 255
  signed_27 : D 27 = 32
  signed_35 : D 35 = 112
  signed_284 : D 284 = 453
  signed_363 : D 363 = 392
  signed_364 : D 364 = 2108
  signed_1443 : D 1443 = 349
  signed_1445 : D 1445 = 1788
  signed_1456 : D 1456 = 650
  signed_5 : D 5 = 32
  signed_251 : D 251 = 327
  signed_261 : D 261 = 255
  signed_262 : D 262 = 254
  signed_283 : D 283 = 687
  signed_34 : D 34 = 32
  signed_45 : D 45 = 281
  signed_47 : D 47 = 765
  signed_338 : D 338 = 472
  signed_362 : D 362 = 1095
  signed_730 : D 730 = 734
  signed_932 : D 932 = 2049
  signed_1131 : D 1131 = 650
  signed_1133 : D 1133 = 349
  signed_1416 : D 1416 = 1842
  signed_82 : D 82 = 92
  signed_83 : D 83 = 108
  signed_99 : D 99 = 92
  signed_100 : D 100 = 1925
  signed_122 : D 122 = 687
  signed_263 : D 263 = 281
  signed_406 : D 406 = 327
  signed_729 : D 729 = 810
  signed_749 : D 749 = 1102
  signed_808 : D 808 = 1621
  signed_893 : D 893 = 1055
  signed_1132 : D 1132 = 483
  signed_1417 : D 1417 = 1856
  signed_16 : D 16 = 377
  signed_1419 : D 1419 = 2098
  signed_1427 : D 1427 = 1925
  signed_9 : D 9 = 1842
  signed_1418 : D 1418 = 2108
  signed_244 : D 244 = 972
  signed_81 : D 81 = 810
  signed_245 : D 245 = 607
  signed_355 : D 355 = 453
  signed_783 : D 783 = 999
  signed_807 : D 807 = 2108
  signed_1457 : D 1457 = 1095
  signed_3 : D 3 = 1856
  signed_282 : D 282 = 472
  signed_298 : D 298 = 2049
  signed_731 : D 731 = 972
  signed_747 : D 747 = 742
  signed_785 : D 785 = 765
  signed_892 : D 892 = 483
  signed_737 : D 737 = 742
  signed_88 : D 88 = 327
  signed_361 : D 361 = 377
  signed_1455 : D 1455 = 1102
  signed_356 : D 356 = 1102
  signed_736 : D 736 = 1095
  signed_1217 : D 1217 = 1055
  signed_29 : D 29 = 392
  signed_748 : D 748 = 765
  signed_891 : D 891 = 810
  signed_1425 : D 1425 = 1842
  signed_46 : D 46 = 1788
  signed_360 : D 360 = 393
  signed_365 : D 365 = 607
  signed_4 : D 4 = 734
  signed_33 : D 33 = 393
  signed_1444 : D 1444 = 2049

theorem not_49_271 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 49 ≠ 271 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 49 258 49 271 320 258 hypothesis (by decide)
  have step0 : I.member (P 33) 258 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 49 258 49 271 A.inside_33_0 hypothesis (by decide)).mp A.inside_33_49
  have step1 : I.member (P 33) 701 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 652 701 258 271 A.inside_33_172 sideB (by decide)).mp A.inside_33_652
  have step2 : I.member (P 33) 338 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 258 338 35 112 A.inside_33_284 A.signed_35 (by decide)).mp step0
  have step3 : I.member (P 33) 364 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 701 338 364 363 392 step1 A.signed_363 (by decide)).mp step2
  have step4 : ¬ I.member (P 33) 9 :=
    fun hz => A.outside_33_83 ((NativeBinary.line_membership_iff I D C E (P 33) 364 83 9 284 453 step3 A.signed_284 (by decide)).mpr hz)
  have step5 : I.member (P 33) 1861 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 364 0 1861 364 2108 step3 A.signed_364 (by decide)).mp A.inside_33_0
  have step6 : I.member (P 33) 1055 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1861 41 1055 1456 650 step5 A.signed_1456 (by decide)).mp A.inside_33_41
  have step7 : I.member (P 33) 1836 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1055 701 1836 1443 349 step6 A.signed_1443 (by decide)).mp step1
  have step8 : I.member (P 33) 22 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1836 41 22 1445 1788 step7 A.signed_1445 (by decide)).mp A.inside_33_41
  have step9 : I.member (P 33) 24 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 22 49 24 27 32 step8 A.signed_27 (by decide)).mp A.inside_33_49
  exact step4 ((NativeBinary.line_membership_iff I D C E (P 33) 24 9 258 15 255 step9 A.signed_15 (by decide)).mpr step0)

theorem not_49_439 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 49 ≠ 439 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 49 417 49 439 479 417 hypothesis (by decide)
  have step0 : I.member (P 33) 417 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 49 417 49 439 A.inside_33_0 hypothesis (by decide)).mp A.inside_33_49
  have step1 : I.member (P 33) 262 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 652 262 479 439 A.inside_33_284 sideA (by decide)).mp A.inside_33_652
  have step2 : I.member (P 33) 19 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 262 19 262 254 A.inside_33_0 A.signed_262 (by decide)).mp step1
  have step3 : I.member (P 33) 253 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 417 253 251 327 A.inside_33_659 A.signed_251 (by decide)).mp step0
  have step4 : ¬ I.member (P 33) 296 :=
    fun hz => A.outside_33_269 ((NativeBinary.line_membership_iff I D C E (P 33) 262 269 296 5 32 step1 A.signed_5 (by decide)).mpr hz)
  have step5 : I.member (P 33) 13 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 19 253 13 261 255 step2 A.signed_261 (by decide)).mp step3
  exact step4 ((NativeBinary.line_membership_iff I D C E (P 33) 13 296 417 283 687 step5 A.signed_283 (by decide)).mpr step0)

theorem not_49_2115 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 49 ≠ 2115 := by
  intro hypothesis
  have step0 : I.member (P 33) 2186 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 49 2186 49 2115 A.inside_33_0 hypothesis (by decide)).mp A.inside_33_49
  have step1 : I.member (P 33) 730 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 2186 730 1131 650 A.inside_33_41 A.signed_1131 (by decide)).mp step0
  have step2 : I.member (P 33) 4 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 730 0 4 730 734 step1 A.signed_730 (by decide)).mp A.inside_33_0
  have step3 : I.member (P 33) 264 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 4 49 264 45 281 step2 A.signed_45 (by decide)).mp A.inside_33_49
  have step4 : I.member (P 33) 985 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 264 284 985 47 765 step3 A.signed_47 (by decide)).mp A.inside_33_284
  have step5 : I.member (P 33) 63 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 264 172 63 338 472 step3 A.signed_338 (by decide)).mp A.inside_33_172
  have step6 : I.member (P 33) 36 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 63 41 36 34 32 step5 A.signed_34 (by decide)).mp A.inside_33_41
  have step7 : I.member (P 33) 299 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 63 0 299 45 281 step5 A.signed_45 (by decide)).mp A.inside_33_0
  have step8 : ¬ I.member (P 33) 1385 :=
    fun hz => A.outside_33_649 ((NativeBinary.line_membership_iff I D C E (P 33) 36 649 1385 362 1095 step6 A.signed_362 (by decide)).mpr hz)
  have step9 : I.member (P 33) 1672 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 299 264 1672 49 2115 step7 hypothesis (by decide)).mp step3
  have step10 : I.member (P 33) 1654 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1672 985 1654 1416 1842 step9 A.signed_1416 (by decide)).mp step4
  have step11 : I.member (P 33) 951 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1654 264 951 1133 349 step10 A.signed_1133 (by decide)).mp step3
  exact step8 ((NativeBinary.line_membership_iff I D C E (P 33) 951 49 1385 932 2049 step11 A.signed_932 (by decide)).mp A.inside_33_49)

theorem not_96_537 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 96 ≠ 537 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 96 684 96 537 465 396 hypothesis (by decide)
  have step0 : I.member (P 33) 572 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 659 572 465 537 A.inside_33_284 sideA (by decide)).mp A.inside_33_659
  have step1 : I.member (P 33) 597 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 572 597 83 108 A.inside_33_652 A.signed_83 (by decide)).mp step0
  have step2 : I.member (P 33) 183 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 597 0 183 465 537 step1 sideA (by decide)).mp A.inside_33_0
  have step3 : I.member (P 33) 697 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 183 652 697 263 281 step2 A.signed_263 (by decide)).mp A.inside_33_652
  have step4 : I.member (P 33) 1630 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 697 597 1630 100 1925 step3 A.signed_100 (by decide)).mp step1
  have step5 : ¬ I.member (P 33) 1620 :=
    fun hz => A.outside_33_1459 ((NativeBinary.line_membership_iff I D C E (P 33) 1630 1459 1620 99 92 step4 A.signed_99 (by decide)).mpr hz)
  have step6 : I.member (P 33) 1468 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1630 172 1468 729 810 step4 A.signed_729 (by decide)).mp A.inside_33_172
  have step7 : I.member (P 33) 1821 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1468 0 1821 749 1102 step6 A.signed_749 (by decide)).mp A.inside_33_0
  have step8 : I.member (P 33) 679 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1468 697 679 1416 1842 step6 A.signed_1416 (by decide)).mp step3
  have step9 : I.member (P 33) 1983 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1821 284 1983 893 1055 step7 A.signed_893 (by decide)).mp A.inside_33_284
  have step10 : I.member (P 33) 607 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 679 597 607 82 92 step8 A.signed_82 (by decide)).mp step1
  have step11 : ¬ I.member (P 33) 610 :=
    fun hz => step5 ((NativeBinary.line_membership_iff I D C E (P 33) 607 1620 610 1417 1856 step10 A.signed_1417 (by decide)).mpr hz)
  have step12 : I.member (P 33) 528 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 607 41 528 406 327 step10 A.signed_406 (by decide)).mp A.inside_33_41
  have step13 : I.member (P 33) 248 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 528 652 248 122 687 step12 A.signed_122 (by decide)).mp A.inside_33_652
  have step14 : I.member (P 33) 972 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 248 607 972 362 1095 step13 A.signed_362 (by decide)).mp step10
  have step15 : I.member (P 33) 1214 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 972 284 1214 808 1621 step14 A.signed_808 (by decide)).mp A.inside_33_284
  have step16 : I.member (P 33) 322 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1214 1983 322 1132 483 step15 A.signed_1132 (by decide)).mp step9
  exact step11 ((NativeBinary.line_membership_iff I D C E (P 33) 322 610 697 396 537 step16 sideB (by decide)).mpr step3)

theorem not_258_187 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 258 ≠ 187 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 258 658 258 187 409 344 hypothesis (by decide)
  have step0 : ¬ I.member (P 33) 258 :=
    fun hz => A.outside_33_658 ((NativeBinary.line_membership_iff I D C E (P 33) 0 658 258 344 187 A.inside_33_0 sideB (by decide)).mpr hz)
  have step1 : I.member (P 33) 338 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 652 338 258 187 A.inside_33_172 hypothesis (by decide)).mp A.inside_33_652
  exact step0 ((NativeBinary.line_membership_iff I D C E (P 33) 284 258 338 35 112 A.inside_33_284 A.signed_35 (by decide)).mpr step1)

theorem not_258_1638 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 258 ≠ 1638 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 258 2118 258 1638 1299 1077 hypothesis (by decide)
  have step0 : I.member (P 33) 1798 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 652 1798 258 1638 A.inside_33_172 hypothesis (by decide)).mp A.inside_33_652
  have step1 : ¬ I.member (P 33) 188 :=
    fun hz => A.outside_33_1805 ((NativeBinary.line_membership_iff I D C E (P 33) 659 1805 188 1077 1638 A.inside_33_659 sideB (by decide)).mpr hz)
  have step2 : I.member (P 33) 290 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1798 290 1419 2098 A.inside_33_49 A.signed_1419 (by decide)).mp step0
  exact step1 ((NativeBinary.line_membership_iff I D C E (P 33) 172 188 290 16 377 A.inside_33_172 A.signed_16 (by decide)).mpr step2)

theorem not_258_1692 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 258 ≠ 1692 := by
  intro hypothesis
  have step0 : I.member (P 33) 1852 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 652 1852 258 1692 A.inside_33_172 hypothesis (by decide)).mp A.inside_33_652
  have step1 : I.member (P 33) 100 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 1852 100 1427 1925 A.inside_33_0 A.signed_1427 (by decide)).mp step0
  have step2 : I.member (P 33) 90 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 100 90 99 92 A.inside_33_172 A.signed_99 (by decide)).mp step1
  have step3 : I.member (P 33) 580 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 90 580 406 327 A.inside_33_659 A.signed_406 (by decide)).mp step2
  exact A.outside_33_1780 ((NativeBinary.line_membership_iff I D C E (P 33) 100 580 1780 258 1692 step1 hypothesis (by decide)).mp step3)

theorem not_343_1690 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 343 ≠ 1690 := by
  intro hypothesis
  have step0 : I.member (P 33) 1763 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 659 1763 343 1690 A.inside_33_0 hypothesis (by decide)).mp A.inside_33_659
  have step1 : ¬ I.member (P 33) 2027 :=
    fun hz => A.outside_33_354 ((NativeBinary.line_membership_iff I D C E (P 33) 41 354 2027 343 1690 A.inside_33_41 hypothesis (by decide)).mpr hz)
  have step2 : I.member (P 33) 293 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 172 1763 293 1418 2108 A.inside_33_172 A.signed_1418 (by decide)).mp step0
  exact step1 ((NativeBinary.line_membership_iff I D C E (P 33) 284 293 2027 9 1842 A.inside_33_284 A.signed_9 (by decide)).mp step2)

theorem not_465_1365 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 465 ≠ 1365 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 465 1143 465 1365 768 1143 hypothesis (by decide)
  have step0 : ¬ I.member (P 33) 526 :=
    fun hz => A.outside_33_940 ((NativeBinary.line_membership_iff I D C E (P 33) 172 940 526 768 1365 A.inside_33_172 sideA (by decide)).mpr hz)
  have step1 : I.member (P 33) 1427 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 659 1427 465 1365 A.inside_33_284 hypothesis (by decide)).mp A.inside_33_659
  have step2 : I.member (P 33) 1254 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 1427 1254 1427 1925 A.inside_33_0 A.signed_1427 (by decide)).mp step1
  exact step0 ((NativeBinary.line_membership_iff I D C E (P 33) 41 526 1254 244 972 A.inside_33_41 A.signed_244 (by decide)).mpr step2)

theorem not_479_1301 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 479 ≠ 1301 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 479 1173 479 1301 805 1173 hypothesis (by decide)
  have step0 : I.member (P 33) 1457 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 284 652 1457 479 1301 A.inside_33_284 hypothesis (by decide)).mp A.inside_33_652
  have step1 : I.member (P 33) 721 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 0 1457 721 1457 1095 A.inside_33_0 A.signed_1457 (by decide)).mp step0
  have step2 : I.member (P 33) 1439 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 1457 1439 1416 1842 A.inside_33_41 A.signed_1416 (by decide)).mp step0
  have step3 : I.member (P 33) 1102 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 1439 1102 807 2108 A.inside_33_659 A.signed_807 (by decide)).mp step2
  have step4 : I.member (P 33) 1173 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1457 1102 1173 355 453 step0 A.signed_355 (by decide)).mp step3
  have step5 : I.member (P 33) 479 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1173 0 479 1173 1301 step4 sideB (by decide)).mp A.inside_33_0
  have step6 : I.member (P 33) 490 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 479 721 490 245 607 step5 A.signed_245 (by decide)).mp step1
  have step7 : I.member (P 33) 1381 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 490 652 1381 81 810 step6 A.signed_81 (by decide)).mp A.inside_33_652
  have step8 : I.member (P 33) 1273 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1381 1439 1273 35 112 step7 A.signed_35 (by decide)).mp step2
  have step9 : ¬ I.member (P 33) 759 :=
    fun hz => A.outside_33_1255 ((NativeBinary.line_membership_iff I D C E (P 33) 1273 1255 759 45 281 step8 A.signed_45 (by decide)).mpr hz)
  have step10 : I.member (P 33) 58 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1273 490 58 783 999 step8 A.signed_783 (by decide)).mp step6
  exact step9 ((NativeBinary.line_membership_iff I D C E (P 33) 58 41 759 47 765 step10 A.signed_47 (by decide)).mp A.inside_33_41)

theorem not_140_1965 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 140 ≠ 1965 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 140 2152 140 1965 1174 1118 hypothesis (by decide)
  have step0 : I.member (P 578) 140 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 0 2152 140 1118 1965 A.inside_578_0 sideB (by decide)).mp A.inside_578_2152
  have step1 : I.member (P 578) 1828 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 786 140 1828 892 483 A.inside_578_786 A.signed_892 (by decide)).mp step0
  have step2 : I.member (P 578) 412 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 886 140 412 749 1102 A.inside_578_886 A.signed_749 (by decide)).mp step0
  have step3 : ¬ I.member (P 578) 1882 :=
    fun hz => A.outside_578_354 ((NativeBinary.line_membership_iff I D C E (P 578) 140 354 1882 298 2049 step0 A.signed_298 (by decide)).mpr hz)
  have step4 : I.member (P 578) 1823 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1828 361 1823 747 742 step1 A.signed_747 (by decide)).mp A.inside_578_361
  have step5 : I.member (P 578) 1131 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1823 0 1131 1456 650 step4 A.signed_1456 (by decide)).mp A.inside_578_0
  have step6 : I.member (P 578) 1879 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1823 786 1879 1118 1965 step4 sideB (by decide)).mp A.inside_578_786
  have step7 : I.member (P 578) 1181 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1131 16 1181 1118 1965 step5 sideB (by decide)).mp A.inside_578_16
  have step8 : I.member (P 578) 1826 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1879 2152 1826 282 472 step6 A.signed_282 (by decide)).mp A.inside_578_2152
  have step9 : I.member (P 578) 1865 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1879 412 1865 747 742 step6 A.signed_747 (by decide)).mp step2
  have step10 : ¬ I.member (P 578) 1134 :=
    fun hz => step3 ((NativeBinary.line_membership_iff I D C E (P 578) 1181 1882 1134 785 765 step7 A.signed_785 (by decide)).mpr hz)
  have step11 : I.member (P 578) 1378 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1826 1823 1378 3 1856 step8 A.signed_3 (by decide)).mp step4
  exact step10 ((NativeBinary.line_membership_iff I D C E (P 578) 1865 1134 1378 731 972 step9 A.signed_731 (by decide)).mpr step11)

theorem not_248_1916 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 248 ≠ 1916 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 248 1668 248 1916 1118 879 hypothesis (by decide)
  have step0 : I.member (P 578) 493 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 0 2152 493 1118 1916 A.inside_578_0 sideA (by decide)).mp A.inside_578_2152
  have step1 : I.member (P 578) 1131 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 16 886 1131 879 1916 A.inside_578_16 sideB (by decide)).mp A.inside_578_886
  have step2 : I.member (P 578) 1823 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 0 1131 1823 1131 650 A.inside_578_0 A.signed_1131 (by decide)).mp step1
  have step3 : I.member (P 578) 1828 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 361 1823 1828 737 742 A.inside_578_361 A.signed_737 (by decide)).mp step2
  have step4 : I.member (P 578) 140 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 786 1828 140 1132 483 A.inside_578_786 A.signed_1132 (by decide)).mp step3
  have step5 : I.member (P 578) 1575 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 786 1823 1575 1118 1916 A.inside_578_786 sideA (by decide)).mp step2
  have step6 : I.member (P 578) 412 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 886 140 412 749 1102 A.inside_578_886 A.signed_749 (by decide)).mp step4
  have step7 : I.member (P 578) 648 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1828 412 648 879 1916 step3 sideB (by decide)).mp step6
  have step8 : I.member (P 578) 929 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1575 412 929 1132 483 step5 A.signed_1132 (by decide)).mp step6
  have step9 : I.member (P 578) 1174 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 648 1823 1174 1132 483 step7 A.signed_1132 (by decide)).mp step2
  have step10 : ¬ I.member (P 578) 1415 :=
    fun hz => A.outside_578_1423 ((NativeBinary.line_membership_iff I D C E (P 578) 929 1423 1415 262 254 step8 A.signed_262 (by decide)).mpr hz)
  exact step10 ((NativeBinary.line_membership_iff I D C E (P 578) 1174 493 1415 1419 2098 step9 A.signed_1419 (by decide)).mp step0)

theorem not_412_1592 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 412 ≠ 1592 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 412 2152 412 1592 1284 1118 hypothesis (by decide)
  have step0 : I.member (P 578) 412 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 0 2152 412 1118 1592 A.inside_578_0 sideB (by decide)).mp A.inside_578_2152
  have step1 : ¬ I.member (P 578) 1823 :=
    fun hz => A.outside_578_1980 ((NativeBinary.line_membership_iff I D C E (P 578) 786 1980 1823 1284 1592 A.inside_578_786 sideA (by decide)).mpr hz)
  have step2 : ¬ I.member (P 578) 1828 :=
    fun hz => step1 ((NativeBinary.line_membership_iff I D C E (P 578) 361 1823 1828 737 742 A.inside_578_361 A.signed_737 (by decide)).mpr hz)
  have step3 : ¬ I.member (P 578) 140 :=
    fun hz => step2 ((NativeBinary.line_membership_iff I D C E (P 578) 786 1828 140 1132 483 A.inside_578_786 A.signed_1132 (by decide)).mpr hz)
  exact step3 ((NativeBinary.line_membership_iff I D C E (P 578) 886 140 412 749 1102 A.inside_578_886 A.signed_749 (by decide)).mpr step0)

theorem not_786_697 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 786 ≠ 697 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 786 2179 786 697 1402 1091 hypothesis (by decide)
  have step0 : I.member (P 578) 2179 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 0 786 2179 786 697 A.inside_578_0 hypothesis (by decide)).mp A.inside_578_786
  have step1 : ¬ I.member (P 578) 2154 :=
    fun hz => A.outside_578_1449 ((NativeBinary.line_membership_iff I D C E (P 578) 361 1449 2154 1091 697 A.inside_578_361 sideB (by decide)).mpr hz)
  exact step1 ((NativeBinary.line_membership_iff I D C E (P 578) 2152 2154 2179 5 32 A.inside_578_2152 A.signed_5 (by decide)).mpr step0)

theorem not_879_493 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 879 ≠ 493 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 879 2152 879 493 1363 1118 hypothesis (by decide)
  have step0 : I.member (P 578) 879 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 0 2152 879 1118 493 A.inside_578_0 sideB (by decide)).mp A.inside_578_2152
  have step1 : I.member (P 578) 2141 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 16 886 2141 879 493 A.inside_578_16 hypothesis (by decide)).mp A.inside_578_886
  have step2 : I.member (P 578) 1514 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 2152 2141 1514 16 377 A.inside_578_2152 A.signed_16 (by decide)).mp step1
  have step3 : I.member (P 578) 794 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1514 786 794 737 742 step2 A.signed_737 (by decide)).mp A.inside_578_786
  have step4 : I.member (P 578) 1419 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 794 2141 1419 1455 1102 step3 A.signed_1455 (by decide)).mp step1
  have step5 : I.member (P 578) 1042 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 794 879 1042 88 327 step3 A.signed_88 (by decide)).mp step0
  have step6 : ¬ I.member (P 578) 924 :=
    fun hz => A.outside_578_1404 ((NativeBinary.line_membership_iff I D C E (P 578) 1419 1404 924 15 255 step4 A.signed_15 (by decide)).mpr hz)
  have step7 : I.member (P 578) 931 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 1419 0 931 1419 2098 step4 A.signed_1419 (by decide)).mp A.inside_578_0
  exact step6 ((NativeBinary.line_membership_iff I D C E (P 578) 1042 924 931 361 377 step5 A.signed_361 (by decide)).mpr step7)

theorem not_130_1093 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 130 ≠ 1093 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 130 990 130 1093 1196 990 hypothesis (by decide)
  have step0 : I.member (P 226) 111 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 11 974 111 990 1093 A.inside_226_11 sideB (by decide)).mp A.inside_226_974
  have step1 : ¬ I.member (P 226) 1233 :=
    fun hz => A.outside_226_373 ((NativeBinary.line_membership_iff I D C E (P 226) 243 373 1233 130 1093 A.inside_226_243 hypothesis (by decide)).mpr hz)
  exact step1 ((NativeBinary.line_membership_iff I D C E (P 226) 487 111 1233 356 1102 A.inside_226_487 A.signed_356 (by decide)).mp step0)

theorem not_732_610 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 732 ≠ 610 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 732 2065 732 610 1333 1214 hypothesis (by decide)
  have step0 : I.member (P 226) 1706 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 120 974 1706 1214 610 A.inside_226_120 sideB (by decide)).mp A.inside_226_974
  have step1 : I.member (P 226) 2065 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 243 1706 2065 736 1095 A.inside_226_243 A.signed_736 (by decide)).mp step0
  have step2 : ¬ I.member (P 226) 1418 :=
    fun hz => A.outside_226_851 ((NativeBinary.line_membership_iff I D C E (P 226) 2065 851 1418 1217 1055 step1 A.signed_1217 (by decide)).mpr hz)
  have step3 : I.member (P 226) 732 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 2065 0 732 1214 610 step1 sideB (by decide)).mp A.inside_226_0
  have step4 : I.member (P 226) 811 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 732 974 811 251 327 step3 A.signed_251 (by decide)).mp A.inside_226_974
  have step5 : I.member (P 226) 807 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 811 120 807 808 1621 step4 A.signed_808 (by decide)).mp A.inside_226_120
  exact step2 ((NativeBinary.line_membership_iff I D C E (P 226) 807 0 1418 807 2108 step5 A.signed_807 (by decide)).mp A.inside_226_0)

theorem not_910_649 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 910 ≠ 649 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 910 1953 910 649 1316 990 hypothesis (by decide)
  have step0 : I.member (P 226) 1881 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 11 974 1881 990 649 A.inside_226_11 sideB (by decide)).mp A.inside_226_974
  have step1 : I.member (P 226) 111 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 120 1881 111 1425 1842 A.inside_226_120 A.signed_1425 (by decide)).mp step0
  have step2 : I.member (P 226) 1233 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 487 111 1233 356 1102 A.inside_226_487 A.signed_356 (by decide)).mp step1
  have step3 : I.member (P 226) 990 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 974 1233 990 262 254 A.inside_226_974 A.signed_262 (by decide)).mp step2
  have step4 : I.member (P 226) 1152 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 1881 990 1152 891 810 step0 A.signed_891 (by decide)).mp step3
  have step5 : ¬ I.member (P 226) 1235 :=
    fun hz => A.outside_226_508 ((NativeBinary.line_membership_iff I D C E (P 226) 111 508 1235 362 1095 step1 A.signed_362 (by decide)).mpr hz)
  have step6 : I.member (P 226) 1934 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 111 1152 1934 1131 650 step1 A.signed_1131 (by decide)).mp step4
  have step7 : I.member (P 226) 1198 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 1233 1934 1198 1457 1095 step2 A.signed_1457 (by decide)).mp step6
  have step8 : I.member (P 226) 1873 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 990 0 1873 990 649 step3 sideB (by decide)).mp A.inside_226_0
  have step9 : I.member (P 226) 1172 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 1152 1873 1172 748 765 step4 A.signed_748 (by decide)).mp step8
  have step10 : ¬ I.member (P 226) 1212 :=
    fun hz => step5 ((NativeBinary.line_membership_iff I D C E (P 226) 1934 1235 1212 1455 1102 step6 A.signed_1455 (by decide)).mpr hz)
  have step11 : I.member (P 226) 1292 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 1198 1172 1292 29 392 step7 A.signed_29 (by decide)).mp step9
  have step12 : I.member (P 226) 1287 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 1292 1233 1287 34 32 step11 A.signed_34 (by decide)).mp step2
  have step13 : I.member (P 226) 808 :=
    (NativeBinary.line_membership_iff I D C E (P 226) 1287 120 808 1419 2098 step12 A.signed_1419 (by decide)).mp A.inside_226_120
  exact step10 ((NativeBinary.line_membership_iff I D C E (P 226) 808 974 1212 283 687 step13 A.signed_283 (by decide)).mp A.inside_226_974)

theorem not_14_2051 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 14 ≠ 2051 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 14 2037 14 2051 1136 1158 hypothesis (by decide)
  have step0 : I.member (P 527) 2183 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 146 157 2183 14 2051 A.inside_527_146 hypothesis (by decide)).mp A.inside_527_157
  have step1 : I.member (P 527) 38 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 736 2183 38 1456 650 A.inside_527_736 A.signed_1456 (by decide)).mp step0
  have step2 : I.member (P 527) 603 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 38 157 603 122 687 step1 A.signed_122 (by decide)).mp A.inside_527_157
  have step3 : ¬ I.member (P 527) 767 :=
    fun hz => A.outside_527_119 ((NativeBinary.line_membership_iff I D C E (P 527) 38 119 767 81 810 step1 A.signed_81 (by decide)).mpr hz)
  have step4 : I.member (P 527) 1090 :=
    (NativeBinary.line_membership_iff I D C E (P 527) 603 362 1090 244 972 step2 A.signed_244 (by decide)).mp A.inside_527_362
  have step5 : ¬ I.member (P 527) 762 :=
    fun hz => step3 ((NativeBinary.line_membership_iff I D C E (P 527) 603 767 762 1136 2051 step2 sideA (by decide)).mpr hz)
  exact step5 ((NativeBinary.line_membership_iff I D C E (P 527) 1090 736 762 363 392 step4 A.signed_363 (by decide)).mp A.inside_527_736)

theorem not_53_1800 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 53 ≠ 1800 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 53 1840 53 1800 1453 1412 hypothesis (by decide)
  have step0 : ¬ I.member (P 689) 46 :=
    fun hz => A.outside_689_1842 ((NativeBinary.line_membership_iff I D C E (P 689) 5 1842 46 1412 1800 A.inside_689_5 sideB (by decide)).mpr hz)
  have step1 : I.member (P 689) 1853 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 13 27 1853 53 1800 A.inside_689_13 hypothesis (by decide)).mp A.inside_689_27
  exact step0 ((NativeBinary.line_membership_iff I D C E (P 689) 0 46 1853 46 1788 A.inside_689_0 A.signed_46 (by decide)).mpr step1)

theorem not_302_185 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 302 ≠ 185 := by
  intro hypothesis
  have step0 : I.member (P 689) 720 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 27 248 720 302 185 A.inside_689_27 hypothesis (by decide)).mp A.inside_689_248
  have step1 : I.member (P 689) 672 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 0 720 672 360 393 A.inside_689_0 A.signed_360 (by decide)).mp step0
  have step2 : I.member (P 689) 236 :=
    (NativeBinary.line_membership_iff I D C E (P 689) 5 720 236 365 607 A.inside_689_5 A.signed_365 (by decide)).mp step0
  exact A.outside_689_366 ((NativeBinary.line_membership_iff I D C E (P 689) 672 236 366 302 185 step1 hypothesis (by decide)).mp step2)

theorem not_343_1589 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Initial I D P) : D 343 ≠ 1589 := by
  intro hypothesis
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 343 1975 343 1589 1374 1034 hypothesis (by decide)
  have step0 : I.member (P 2608) 1456 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 82 1113 1456 1034 1589 A.inside_2608_82 sideB (by decide)).mp A.inside_2608_1113
  have step1 : I.member (P 2608) 1498 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 0 1456 1498 1456 650 A.inside_2608_0 A.signed_1456 (by decide)).mp step0
  have step2 : I.member (P 2608) 37 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1494 1498 37 4 734 A.inside_2608_1494 A.signed_4 (by decide)).mp step1
  have step3 : I.member (P 2608) 968 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1456 37 968 1419 2098 step0 A.signed_1419 (by decide)).mp step2
  have step4 : I.member (P 2608) 12 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 37 10 12 27 32 step2 A.signed_27 (by decide)).mp A.inside_2608_10
  have step5 : I.member (P 2608) 944 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 12 1456 944 1444 2049 step4 A.signed_1444 (by decide)).mp step0
  have step6 : ¬ I.member (P 2608) 1844 :=
    fun hz => A.outside_2608_9 ((NativeBinary.line_membership_iff I D C E (P 2608) 12 9 1844 3 1856 step4 A.signed_3 (by decide)).mpr hz)
  have step7 : I.member (P 2608) 1034 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 944 968 1034 33 393 step5 A.signed_33 (by decide)).mp step3
  have step8 : I.member (P 2608) 1041 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1034 1113 1041 82 92 step7 A.signed_82 (by decide)).mp A.inside_2608_1113
  have step9 : I.member (P 2608) 1357 :=
    (NativeBinary.line_membership_iff I D C E (P 2608) 1041 10 1357 1034 1589 step8 sideB (by decide)).mp A.inside_2608_10
  exact step6 ((NativeBinary.line_membership_iff I D C E (P 2608) 1357 1113 1844 244 972 step9 A.signed_244 (by decide)).mp A.inside_2608_1113)

end PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo

#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_49_271
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_49_439
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_49_2115
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_96_537
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_258_187
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_258_1638
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_258_1692
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_343_1690
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_465_1365
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_479_1301
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_140_1965
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_248_1916
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_412_1592
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_786_697
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_879_493
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_130_1093
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_732_610
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_910_649
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_14_2051
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_53_1800
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_302_185
#print axioms PlaneTranslateCertificate.JunctionFamily.BareTwentyTwo.not_343_1589
