import NativeJunctionOrbit
import CommonSignedPlane

namespace PlaneTranslateCertificate.JunctionFamily.TranslatedInitial

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- Original signed and marked membership records for the translated-plane deductions. -/
structure Original {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (P : Nat → Plane) : Prop where
  inside_1_0 : I.member (P 1) 0
  inside_1_3 : I.member (P 1) 3
  inside_1_123 : I.member (P 1) 123
  inside_1_490 : I.member (P 1) 490
  inside_1_569 : I.member (P 1) 569
  inside_1_1862 : I.member (P 1) 1862
  inside_1_1864 : I.member (P 1) 1864
  inside_13_0 : I.member (P 13) 0
  inside_13_11 : I.member (P 13) 11
  inside_13_63 : I.member (P 13) 63
  outside_13_79 : ¬ I.member (P 13) 79
  inside_13_243 : I.member (P 13) 243
  inside_13_345 : I.member (P 13) 345
  inside_13_379 : I.member (P 13) 379
  inside_33_0 : I.member (P 33) 0
  outside_33_29 : ¬ I.member (P 33) 29
  inside_33_41 : I.member (P 33) 41
  inside_33_49 : I.member (P 33) 49
  outside_33_84 : ¬ I.member (P 33) 84
  outside_33_150 : ¬ I.member (P 33) 150
  inside_33_172 : I.member (P 33) 172
  inside_33_284 : I.member (P 33) 284
  outside_33_343 : ¬ I.member (P 33) 343
  outside_33_529 : ¬ I.member (P 33) 529
  outside_33_581 : ¬ I.member (P 33) 581
  outside_33_585 : ¬ I.member (P 33) 585
  outside_33_629 : ¬ I.member (P 33) 629
  outside_33_644 : ¬ I.member (P 33) 644
  inside_33_652 : I.member (P 33) 652
  inside_33_659 : I.member (P 33) 659
  outside_33_1347 : ¬ I.member (P 33) 1347
  outside_33_1416 : ¬ I.member (P 33) 1416
  outside_33_1617 : ¬ I.member (P 33) 1617
  inside_45_0 : I.member (P 45) 0
  outside_45_39 : ¬ I.member (P 45) 39
  inside_45_45 : I.member (P 45) 45
  inside_45_190 : I.member (P 45) 190
  inside_45_263 : I.member (P 45) 263
  inside_45_282 : I.member (P 45) 282
  outside_45_288 : ¬ I.member (P 45) 288
  inside_45_302 : I.member (P 45) 302
  inside_45_1003 : I.member (P 45) 1003
  inside_58_0 : I.member (P 58) 0
  inside_58_17 : I.member (P 58) 17
  outside_58_27 : ¬ I.member (P 58) 27
  inside_58_258 : I.member (P 58) 258
  outside_58_330 : ¬ I.member (P 58) 330
  inside_58_605 : I.member (P 58) 605
  inside_58_737 : I.member (P 58) 737
  inside_58_980 : I.member (P 58) 980
  inside_59_0 : I.member (P 59) 0
  inside_59_251 : I.member (P 59) 251
  inside_59_332 : I.member (P 59) 332
  inside_59_980 : I.member (P 59) 980
  inside_59_1090 : I.member (P 59) 1090
  outside_59_1094 : ¬ I.member (P 59) 1094
  inside_74_0 : I.member (P 74) 0
  inside_74_16 : I.member (P 74) 16
  inside_74_361 : I.member (P 74) 361
  inside_74_743 : I.member (P 74) 743
  outside_74_747 : ¬ I.member (P 74) 747
  inside_74_814 : I.member (P 74) 814
  inside_74_1095 : I.member (P 74) 1095
  inside_78_0 : I.member (P 78) 0
  outside_78_16 : ¬ I.member (P 78) 16
  outside_78_87 : ¬ I.member (P 78) 87
  inside_78_101 : I.member (P 78) 101
  inside_78_355 : I.member (P 78) 355
  outside_78_362 : ¬ I.member (P 78) 362
  inside_78_1845 : I.member (P 78) 1845
  inside_78_1861 : I.member (P 78) 1861
  inside_162_0 : I.member (P 162) 0
  inside_162_5 : I.member (P 162) 5
  inside_162_62 : I.member (P 162) 62
  inside_162_116 : I.member (P 162) 116
  inside_164_0 : I.member (P 164) 0
  inside_164_16 : I.member (P 164) 16
  inside_164_71 : I.member (P 164) 71
  outside_164_486 : ¬ I.member (P 164) 486
  inside_164_1062 : I.member (P 164) 1062
  inside_176_0 : I.member (P 176) 0
  inside_176_17 : I.member (P 176) 17
  inside_176_78 : I.member (P 176) 78
  outside_176_360 : ¬ I.member (P 176) 360
  inside_176_372 : I.member (P 176) 372
  inside_196_0 : I.member (P 196) 0
  inside_196_11 : I.member (P 196) 11
  inside_196_96 : I.member (P 196) 96
  inside_196_243 : I.member (P 196) 243
  inside_196_259 : I.member (P 196) 259
  outside_196_332 : ¬ I.member (P 196) 332
  inside_196_604 : I.member (P 196) 604
  outside_196_2113 : ¬ I.member (P 196) 2113
  inside_268_0 : I.member (P 268) 0
  inside_268_53 : I.member (P 268) 53
  inside_268_63 : I.member (P 268) 63
  inside_268_240 : I.member (P 268) 240
  inside_268_299 : I.member (P 268) 299
  inside_268_727 : I.member (P 268) 727
  inside_272_0 : I.member (P 272) 0
  inside_272_83 : I.member (P 272) 83
  inside_272_90 : I.member (P 272) 90
  inside_272_162 : I.member (P 272) 162
  inside_321_0 : I.member (P 321) 0
  outside_321_101 : ¬ I.member (P 321) 101
  inside_321_120 : I.member (P 321) 120
  inside_321_487 : I.member (P 321) 487
  inside_321_566 : I.member (P 321) 566
  inside_321_1620 : I.member (P 321) 1620
  inside_360_121 : I.member (P 360) 121
  inside_360_245 : I.member (P 360) 245
  inside_360_365 : I.member (P 360) 365
  inside_360_849 : I.member (P 360) 849
  inside_360_1617 : I.member (P 360) 1617
  outside_360_1620 : ¬ I.member (P 360) 1620
  inside_404_33 : I.member (P 404) 33
  inside_404_356 : I.member (P 404) 356
  inside_404_360 : I.member (P 404) 360
  inside_404_714 : I.member (P 404) 714
  inside_404_749 : I.member (P 404) 749
  outside_404_1823 : ¬ I.member (P 404) 1823
  inside_794_0 : I.member (P 794) 0
  inside_794_15 : I.member (P 794) 15
  inside_794_54 : I.member (P 794) 54
  inside_794_59 : I.member (P 794) 59
  inside_794_249 : I.member (P 794) 249
  inside_989_0 : I.member (P 989) 0
  inside_989_44 : I.member (P 989) 44
  inside_989_167 : I.member (P 989) 167
  inside_989_406 : I.member (P 989) 406
  inside_989_651 : I.member (P 989) 651
  inside_1611_0 : I.member (P 1611) 0
  inside_1611_100 : I.member (P 1611) 100
  inside_1611_486 : I.member (P 1611) 486
  outside_1611_1275 : ¬ I.member (P 1611) 1275
  inside_1611_1852 : I.member (P 1611) 1852
  inside_1638_0 : I.member (P 1638) 0
  inside_1638_33 : I.member (P 1638) 33
  inside_1638_360 : I.member (P 1638) 360
  inside_1638_488 : I.member (P 1638) 488
  inside_1638_1216 : I.member (P 1638) 1216
  outside_1723_81 : ¬ I.member (P 1723) 81
  inside_1723_245 : I.member (P 1723) 245
  inside_1723_365 : I.member (P 1723) 365
  inside_1723_490 : I.member (P 1723) 490
  inside_1723_569 : I.member (P 1723) 569
  inside_1803_0 : I.member (P 1803) 0
  inside_1803_16 : I.member (P 1803) 16
  outside_1803_127 : ¬ I.member (P 1803) 127
  inside_1803_361 : I.member (P 1803) 361
  inside_1803_513 : I.member (P 1803) 513
  inside_2078_0 : I.member (P 2078) 0
  inside_2078_283 : I.member (P 2078) 283
  inside_2078_407 : I.member (P 2078) 407
  inside_2078_708 : I.member (P 2078) 708
  inside_2078_722 : I.member (P 2078) 722
  signed_3 : D 3 = 1856
  signed_5 : D 5 = 32
  signed_9 : D 9 = 1842
  signed_11 : D 11 = 254
  signed_16 : D 16 = 377
  signed_27 : D 27 = 32
  signed_28 : D 28 = 108
  signed_29 : D 29 = 392
  signed_33 : D 33 = 393
  signed_34 : D 34 = 32
  signed_45 : D 45 = 281
  signed_46 : D 46 = 1788
  signed_47 : D 47 = 765
  signed_82 : D 82 = 92
  signed_88 : D 88 = 327
  signed_89 : D 89 = 112
  signed_100 : D 100 = 1925
  signed_101 : D 101 = 453
  signed_135 : D 135 = 112
  signed_136 : D 136 = 108
  signed_137 : D 137 = 472
  signed_243 : D 243 = 254
  signed_244 : D 244 = 972
  signed_245 : D 245 = 607
  signed_250 : D 250 = 2098
  signed_251 : D 251 = 327
  signed_262 : D 262 = 254
  signed_263 : D 263 = 281
  signed_282 : D 282 = 472
  signed_297 : D 297 = 999
  signed_298 : D 298 = 2049
  signed_299 : D 299 = 281
  signed_336 : D 336 = 393
  signed_337 : D 337 = 392
  signed_338 : D 338 = 472
  signed_355 : D 355 = 453
  signed_356 : D 356 = 1102
  signed_360 : D 360 = 393
  signed_361 : D 361 = 377
  signed_362 : D 362 = 1095
  signed_363 : D 363 = 392
  signed_364 : D 364 = 2108
  signed_365 : D 365 = 607
  signed_405 : D 405 = 1055
  signed_407 : D 407 = 687
  signed_730 : D 730 = 734
  signed_731 : D 731 = 972
  signed_735 : D 735 = 734
  signed_737 : D 737 = 742
  signed_747 : D 747 = 742
  signed_748 : D 748 = 765
  signed_749 : D 749 = 1102
  signed_783 : D 783 = 999
  signed_784 : D 784 = 349
  signed_785 : D 785 = 765
  signed_808 : D 808 = 1621
  signed_809 : D 809 = 650
  signed_891 : D 891 = 810
  signed_893 : D 893 = 1055
  signed_930 : D 930 = 1621
  signed_1131 : D 1131 = 650
  signed_1132 : D 1132 = 483
  signed_1215 : D 1215 = 999
  signed_1217 : D 1217 = 1055
  signed_1416 : D 1416 = 1842
  signed_1425 : D 1425 = 1842
  signed_1426 : D 1426 = 1788
  signed_1444 : D 1444 = 2049
  signed_1445 : D 1445 = 1788
  signed_1455 : D 1455 = 1102
  signed_1456 : D 1456 = 650
  signed_1457 : D 1457 = 1095

theorem not_258_1596 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 258 ≠ 1596 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 258 2103 258 1596 1422 1173 tested (by decide)
  have v0 : I.member (I.translatePlane 101 (P 33)) 101 :=
    move_member_to_label I D E (P 33) 101 0 101 A.inside_33_0 (by decide)
  have v1 : I.member (I.translatePlane 101 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 101 172 0 A.inside_33_172 (by decide)
  have v2 : I.member (I.translatePlane 101 (P 33)) 355 :=
    move_member_to_label I D E (P 33) 101 284 355 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 1774 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 1774 258 1596 A.inside_33_652 tested (by decide)).mp A.inside_33_172
  have v4 : I.member (I.translatePlane 101 (P 33)) 1845 :=
    move_member_to_label I D E (P 33) 101 1774 1845 v3 (by decide)
  have planes : (I.translatePlane 101 (P 33)) = (P 78) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 101 (P 33)) (P 78) 101 0 355 1845 v0 v1 v2 v4 A.inside_78_101 A.inside_78_0 A.inside_78_355 A.inside_78_1845 (by decide)
  have v5 : I.member (I.translatePlane 101 (P 33)) 487 :=
    move_member_to_label I D E (P 33) 101 659 487 A.inside_33_659 (by decide)
  have v6 : I.member (P 78) 487 := planes ▸ v5
  have v7 : I.member (P 78) 16 :=
    (NativeBinary.line_membership_iff I D C E (P 78) 1861 487 16 1173 1596 A.inside_78_1861 sideB (by decide)).mp v6
  exact A.outside_78_16 v7

theorem not_258_1954 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 258 ≠ 1954 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 258 1705 258 1954 743 1223 tested (by decide)
  have v0 : I.member (I.translatePlane 814 (P 33)) 814 :=
    move_member_to_label I D E (P 33) 814 0 814 A.inside_33_0 (by decide)
  have v1 : I.member (I.translatePlane 814 (P 33)) 743 :=
    move_member_to_label I D E (P 33) 814 172 743 A.inside_33_172 (by decide)
  have v2 : I.member (I.translatePlane 814 (P 33)) 1095 :=
    move_member_to_label I D E (P 33) 814 284 1095 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 1628 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 1628 258 1954 A.inside_33_652 tested (by decide)).mp A.inside_33_172
  have v4 : I.member (I.translatePlane 814 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 814 1628 0 v3 (by decide)
  have planes : (I.translatePlane 814 (P 33)) = (P 74) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 814 (P 33)) (P 74) 814 743 1095 0 v0 v1 v2 v4 A.inside_74_814 A.inside_74_743 A.inside_74_1095 A.inside_74_0 (by decide)
  have v5 : I.member (I.translatePlane 814 (P 33)) 1227 :=
    move_member_to_label I D E (P 33) 814 659 1227 A.inside_33_659 (by decide)
  have v6 : I.member (P 74) 1227 := planes ▸ v5
  have v7 : I.member (P 74) 747 :=
    (NativeBinary.line_membership_iff I D C E (P 74) 16 1227 747 1223 1954 A.inside_74_16 sideB (by decide)).mp v6
  exact A.outside_74_747 v7

theorem not_332_1134 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 332 ≠ 1134 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 332 814 332 1134 1223 814 tested (by decide)
  have v0 : I.member (I.translatePlane 652 (P 74)) 41 :=
    move_member_to_label I D E (P 74) 652 361 41 A.inside_74_361 (by decide)
  have v1 : I.member (I.translatePlane 652 (P 74)) 652 :=
    move_member_to_label I D E (P 74) 652 0 652 A.inside_74_0 (by decide)
  have v2 : I.member (I.translatePlane 652 (P 74)) 659 :=
    move_member_to_label I D E (P 74) 652 16 659 A.inside_74_16 (by decide)
  have v3 : I.member (I.translatePlane 652 (P 74)) 1223 :=
    move_member_to_label I D E (P 74) 652 814 1223 A.inside_74_814 (by decide)
  have v4 : I.member (P 33) 1223 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 0 1223 332 1134 A.inside_33_652 tested (by decide)).mp A.inside_33_0
  have planes : (I.translatePlane 652 (P 74)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 652 (P 74)) (P 33) 41 652 659 1223 v0 v1 v2 v3 A.inside_33_41 A.inside_33_652 A.inside_33_659 v4 (by decide)
  have v5 : I.member (I.translatePlane 652 (P 74)) 1392 :=
    move_member_to_label I D E (P 74) 652 743 1392 A.inside_74_743 (by decide)
  have v6 : I.member (P 33) 1392 := planes ▸ v5
  have v7 : I.member (P 33) 581 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1392 172 581 1223 1134 v6 sideA (by decide)).mp A.inside_33_172
  exact A.outside_33_581 v7

theorem not_332_1697 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 332 ≠ 1697 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 332 2103 332 1697 1253 1173 tested (by decide)
  have v0 : I.member (I.translatePlane 101 (P 33)) 101 :=
    move_member_to_label I D E (P 33) 101 0 101 A.inside_33_0 (by decide)
  have v1 : I.member (I.translatePlane 101 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 101 172 0 A.inside_33_172 (by decide)
  have v2 : I.member (I.translatePlane 101 (P 33)) 355 :=
    move_member_to_label I D E (P 33) 101 284 355 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 1774 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 0 1774 332 1697 A.inside_33_652 tested (by decide)).mp A.inside_33_0
  have v4 : I.member (I.translatePlane 101 (P 33)) 1845 :=
    move_member_to_label I D E (P 33) 101 1774 1845 v3 (by decide)
  have planes : (I.translatePlane 101 (P 33)) = (P 78) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 101 (P 33)) (P 78) 101 0 355 1845 v0 v1 v2 v4 A.inside_78_101 A.inside_78_0 A.inside_78_355 A.inside_78_1845 (by decide)
  have v5 : I.member (I.translatePlane 101 (P 33)) 487 :=
    move_member_to_label I D E (P 33) 101 659 487 A.inside_33_659 (by decide)
  have v6 : I.member (P 78) 487 := planes ▸ v5
  have v7 : I.member (P 78) 87 :=
    (NativeBinary.line_membership_iff I D C E (P 78) 1861 487 87 1173 1697 A.inside_78_1861 sideB (by decide)).mp v6
  exact A.outside_78_87 v7

theorem not_332_2025 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 332 ≠ 2025 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 332 1705 332 2025 814 1223 tested (by decide)
  have v0 : I.member (I.translatePlane 1628 (P 74)) 0 :=
    move_member_to_label I D E (P 74) 1628 814 0 A.inside_74_814 (by decide)
  have v1 : I.member (I.translatePlane 1628 (P 74)) 172 :=
    move_member_to_label I D E (P 74) 1628 743 172 A.inside_74_743 (by decide)
  have v2 : I.member (I.translatePlane 1628 (P 74)) 284 :=
    move_member_to_label I D E (P 74) 1628 1095 284 A.inside_74_1095 (by decide)
  have v3 : I.member (I.translatePlane 1628 (P 74)) 1628 :=
    move_member_to_label I D E (P 74) 1628 0 1628 A.inside_74_0 (by decide)
  have v4 : I.member (P 33) 1628 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 0 1628 332 2025 A.inside_33_652 tested (by decide)).mp A.inside_33_0
  have planes : (I.translatePlane 1628 (P 74)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 1628 (P 74)) (P 33) 0 172 284 1628 v0 v1 v2 v3 A.inside_33_0 A.inside_33_172 A.inside_33_284 v4 (by decide)
  have v5 : I.member (I.translatePlane 1628 (P 74)) 1632 :=
    move_member_to_label I D E (P 74) 1628 16 1632 A.inside_74_16 (by decide)
  have v6 : I.member (P 33) 1632 := planes ▸ v5
  have v7 : I.member (P 33) 16 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1632 659 16 1223 2025 v6 sideB (by decide)).mp A.inside_33_659
  have v8 : I.member (P 33) 709 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 652 709 336 393 v7 A.signed_336 (by decide)).mp A.inside_33_652
  have v9 : I.member (P 33) 1455 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 709 0 1455 356 1102 v8 A.signed_356 (by decide)).mp A.inside_33_0
  have v10 : I.member (P 33) 14 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 41 14 34 32 v7 A.signed_34 (by decide)).mp A.inside_33_41
  have v11 : I.member (P 33) 943 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1455 14 943 1444 2049 v9 A.signed_1444 (by decide)).mp v10
  have v12 : I.member (P 33) 622 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 943 1632 622 809 650 v11 A.signed_809 (by decide)).mp v6
  have v13 : I.member (P 33) 575 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 709 172 575 282 472 v8 A.signed_282 (by decide)).mp A.inside_33_172
  have v14 : I.member (P 33) 629 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 622 575 629 34 32 v12 A.signed_34 (by decide)).mp v13
  exact A.outside_33_629 v14

theorem not_343_1150 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 343 ≠ 1150 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 343 834 343 1150 1223 834 tested (by decide)
  have v0 : I.member (I.translatePlane 652 (P 74)) 41 :=
    move_member_to_label I D E (P 74) 652 361 41 A.inside_74_361 (by decide)
  have v1 : I.member (I.translatePlane 652 (P 74)) 652 :=
    move_member_to_label I D E (P 74) 652 0 652 A.inside_74_0 (by decide)
  have v2 : I.member (I.translatePlane 652 (P 74)) 659 :=
    move_member_to_label I D E (P 74) 652 16 659 A.inside_74_16 (by decide)
  have v3 : I.member (I.translatePlane 652 (P 74)) 1223 :=
    move_member_to_label I D E (P 74) 652 814 1223 A.inside_74_814 (by decide)
  have v4 : I.member (P 33) 1223 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 1223 343 1150 A.inside_33_659 tested (by decide)).mp A.inside_33_0
  have planes : (I.translatePlane 652 (P 74)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 652 (P 74)) (P 33) 41 652 659 1223 v0 v1 v2 v3 A.inside_33_41 A.inside_33_652 A.inside_33_659 v4 (by decide)
  have v5 : I.member (I.translatePlane 652 (P 74)) 1392 :=
    move_member_to_label I D E (P 74) 652 743 1392 A.inside_74_743 (by decide)
  have v6 : I.member (P 33) 1392 := planes ▸ v5
  have v7 : I.member (P 33) 585 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1392 172 585 1223 1150 v6 sideA (by decide)).mp A.inside_33_172
  exact A.outside_33_585 v7

theorem not_369_1635 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 369 ≠ 1635 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 369 2103 369 1635 1272 1173 tested (by decide)
  have v0 : I.member (I.translatePlane 172 (P 78)) 0 :=
    move_member_to_label I D E (P 78) 172 101 0 A.inside_78_101 (by decide)
  have v1 : I.member (I.translatePlane 172 (P 78)) 172 :=
    move_member_to_label I D E (P 78) 172 0 172 A.inside_78_0 (by decide)
  have v2 : I.member (I.translatePlane 172 (P 78)) 284 :=
    move_member_to_label I D E (P 78) 172 355 284 A.inside_78_355 (by decide)
  have v3 : I.member (I.translatePlane 172 (P 78)) 1774 :=
    move_member_to_label I D E (P 78) 172 1845 1774 A.inside_78_1845 (by decide)
  have v4 : I.member (P 33) 1774 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 49 1774 369 1635 A.inside_33_652 tested (by decide)).mp A.inside_33_49
  have planes : (I.translatePlane 172 (P 78)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 172 (P 78)) (P 33) 0 172 284 1774 v0 v1 v2 v3 A.inside_33_0 A.inside_33_172 A.inside_33_284 v4 (by decide)
  have v5 : I.member (I.translatePlane 172 (P 78)) 1763 :=
    move_member_to_label I D E (P 78) 172 1861 1763 A.inside_78_1861 (by decide)
  have v6 : I.member (P 33) 1763 := planes ▸ v5
  have v7 : I.member (P 33) 29 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1763 659 29 1173 1635 v6 sideB (by decide)).mp A.inside_33_659
  exact A.outside_33_29 v7

theorem not_369_2074 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 369 ≠ 2074 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 369 1705 369 2074 863 1223 tested (by decide)
  have v0 : I.member (I.translatePlane 1628 (P 74)) 0 :=
    move_member_to_label I D E (P 74) 1628 814 0 A.inside_74_814 (by decide)
  have v1 : I.member (I.translatePlane 1628 (P 74)) 172 :=
    move_member_to_label I D E (P 74) 1628 743 172 A.inside_74_743 (by decide)
  have v2 : I.member (I.translatePlane 1628 (P 74)) 284 :=
    move_member_to_label I D E (P 74) 1628 1095 284 A.inside_74_1095 (by decide)
  have v3 : I.member (I.translatePlane 1628 (P 74)) 1628 :=
    move_member_to_label I D E (P 74) 1628 0 1628 A.inside_74_0 (by decide)
  have v4 : I.member (P 33) 1628 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 49 1628 369 2074 A.inside_33_652 tested (by decide)).mp A.inside_33_49
  have planes : (I.translatePlane 1628 (P 74)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 1628 (P 74)) (P 33) 0 172 284 1628 v0 v1 v2 v3 A.inside_33_0 A.inside_33_172 A.inside_33_284 v4 (by decide)
  have v5 : I.member (I.translatePlane 1628 (P 74)) 1632 :=
    move_member_to_label I D E (P 74) 1628 16 1632 A.inside_74_16 (by decide)
  have v6 : I.member (P 33) 1632 := planes ▸ v5
  have v7 : I.member (P 33) 29 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1632 659 29 1223 2074 v6 sideB (by decide)).mp A.inside_33_659
  exact A.outside_33_29 v7

theorem not_479_1870 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 479 ≠ 1870 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 479 1502 479 1870 1173 805 tested (by decide)
  have v0 : I.member (I.translatePlane 101 (P 33)) 101 :=
    move_member_to_label I D E (P 33) 101 0 101 A.inside_33_0 (by decide)
  have v1 : I.member (I.translatePlane 101 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 101 172 0 A.inside_33_172 (by decide)
  have v2 : I.member (I.translatePlane 101 (P 33)) 355 :=
    move_member_to_label I D E (P 33) 101 284 355 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 1774 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 1774 479 1870 A.inside_33_652 tested (by decide)).mp A.inside_33_284
  have v4 : I.member (I.translatePlane 101 (P 33)) 1845 :=
    move_member_to_label I D E (P 33) 101 1774 1845 v3 (by decide)
  have planes : (I.translatePlane 101 (P 33)) = (P 78) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 101 (P 33)) (P 78) 101 0 355 1845 v0 v1 v2 v4 A.inside_78_101 A.inside_78_0 A.inside_78_355 A.inside_78_1845 (by decide)
  have v5 : I.member (I.translatePlane 101 (P 33)) 487 :=
    move_member_to_label I D E (P 33) 101 659 487 A.inside_33_659 (by decide)
  have v6 : I.member (P 78) 487 := planes ▸ v5
  have v7 : I.member (P 78) 362 :=
    (NativeBinary.line_membership_iff I D C E (P 78) 1861 487 362 1173 1870 A.inside_78_1861 sideA (by decide)).mp v6
  exact A.outside_78_362 v7

theorem not_38_702 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 38 ≠ 702 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 38 694 38 702 343 389 tested (by decide)
  have v0 : I.member (I.translatePlane 79 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 79 41 0 A.inside_33_41 (by decide)
  have v1 : I.member (I.translatePlane 79 (P 33)) 11 :=
    move_member_to_label I D E (P 33) 79 49 11 A.inside_33_49 (by decide)
  have v2 : I.member (I.translatePlane 79 (P 33)) 243 :=
    move_member_to_label I D E (P 33) 79 284 243 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 73 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 73 343 702 A.inside_33_659 sideA (by decide)).mp A.inside_33_0
  have v4 : I.member (I.translatePlane 79 (P 33)) 44 :=
    move_member_to_label I D E (P 33) 79 73 44 v3 (by decide)
  have v5 : I.member (P 13) 371 :=
    (NativeBinary.line_membership_iff I D C E (P 13) 379 63 371 343 702 A.inside_13_379 sideA (by decide)).mp A.inside_13_63
  have v6 : I.member (P 13) 44 :=
    (NativeBinary.line_membership_iff I D C E (P 13) 371 11 44 360 393 v5 A.signed_360 (by decide)).mp A.inside_13_11
  have planes : (I.translatePlane 79 (P 33)) = (P 13) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 79 (P 33)) (P 13) 0 11 243 44 v0 v1 v2 v4 A.inside_13_0 A.inside_13_11 A.inside_13_243 v6 (by decide)
  have v7 : I.member (I.translatePlane 79 (P 33)) 79 :=
    move_member_to_label I D E (P 33) 79 0 79 A.inside_33_0 (by decide)
  have v8 : I.member (P 13) 79 := planes ▸ v7
  exact A.outside_13_79 v8

theorem not_39_339 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 39 ≠ 339 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 39 381 39 339 369 381 tested (by decide)
  have v0 : I.member (I.translatePlane 2182 (P 33)) 2123 :=
    move_member_to_label I D E (P 33) 2182 49 2123 A.inside_33_49 (by decide)
  have v1 : I.member (I.translatePlane 2182 (P 33)) 2084 :=
    move_member_to_label I D E (P 33) 2182 172 2084 A.inside_33_172 (by decide)
  have v2 : I.member (I.translatePlane 2182 (P 33)) 1839 :=
    move_member_to_label I D E (P 33) 2182 659 1839 A.inside_33_659 (by decide)
  have v3 : I.member (P 33) 721 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 49 721 369 339 A.inside_33_652 sideA (by decide)).mp A.inside_33_49
  have v4 : I.member (P 33) 1457 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 721 0 1457 362 1095 v3 A.signed_362 (by decide)).mp A.inside_33_0
  have v5 : I.member (P 33) 1439 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1457 41 1439 1416 1842 v4 A.signed_1416 (by decide)).mp A.inside_33_41
  have v6 : I.member (I.translatePlane 2182 (P 33)) 369 :=
    move_member_to_label I D E (P 33) 2182 1439 369 v5 (by decide)
  have v7 : I.member (P 176) 369 :=
    (NativeBinary.line_membership_iff I D C E (P 176) 78 0 369 39 339 A.inside_176_78 tested (by decide)).mp A.inside_176_0
  have v8 : I.member (P 176) 2123 :=
    (NativeBinary.line_membership_iff I D C E (P 176) 369 372 2123 3 1856 v7 A.signed_3 (by decide)).mp A.inside_176_372
  have v9 : I.member (P 176) 1839 :=
    (NativeBinary.line_membership_iff I D C E (P 176) 369 17 1839 364 2108 v7 A.signed_364 (by decide)).mp A.inside_176_17
  have v10 : I.member (P 176) 2084 :=
    (NativeBinary.line_membership_iff I D C E (P 176) 2123 1839 2084 365 607 v8 A.signed_365 (by decide)).mp v9
  have planes : (I.translatePlane 2182 (P 33)) = (P 176) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 2182 (P 33)) (P 176) 2123 2084 1839 369 v0 v1 v2 v6 v8 v10 v9 v7 (by decide)
  have v11 : I.member (I.translatePlane 2182 (P 33)) 360 :=
    move_member_to_label I D E (P 33) 2182 1457 360 v4 (by decide)
  have v12 : I.member (P 176) 360 := planes ▸ v11
  exact A.outside_176_360 v12

theorem not_40_587 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 40 ≠ 587 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 40 637 40 587 465 455 tested (by decide)
  have v0 : I.member (I.translatePlane 41 (P 794)) 41 :=
    move_member_to_label I D E (P 794) 41 0 41 A.inside_794_0 (by decide)
  have v1 : I.member (I.translatePlane 41 (P 794)) 16 :=
    move_member_to_label I D E (P 794) 41 59 16 A.inside_794_59 (by decide)
  have v2 : I.member (I.translatePlane 41 (P 794)) 14 :=
    move_member_to_label I D E (P 794) 41 54 14 A.inside_794_54 (by decide)
  have v3 : I.member (P 794) 603 :=
    (NativeBinary.line_membership_iff I D C E (P 794) 59 15 603 40 587 A.inside_794_59 tested (by decide)).mp A.inside_794_15
  have v4 : I.member (P 794) 278 :=
    (NativeBinary.line_membership_iff I D C E (P 794) 603 249 278 363 392 v3 A.signed_363 (by decide)).mp A.inside_794_249
  have v5 : I.member (I.translatePlane 41 (P 794)) 307 :=
    move_member_to_label I D E (P 794) 41 278 307 v4 (by decide)
  have v6 : I.member (P 33) 709 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 709 465 587 A.inside_33_659 sideA (by decide)).mp A.inside_33_284
  have v7 : I.member (P 33) 16 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 709 652 16 33 393 v6 A.signed_33 (by decide)).mp A.inside_33_652
  have v8 : I.member (P 33) 14 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 41 14 34 32 v7 A.signed_34 (by decide)).mp A.inside_33_41
  have v9 : I.member (P 33) 361 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 0 361 16 377 v7 A.signed_16 (by decide)).mp A.inside_33_0
  have v10 : I.member (P 33) 307 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 361 284 307 89 112 v9 A.signed_89 (by decide)).mp A.inside_33_284
  have planes : (I.translatePlane 41 (P 794)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 41 (P 794)) (P 33) 41 16 14 307 v0 v1 v2 v5 A.inside_33_41 v7 v8 v10 (by decide)
  have v11 : I.member (I.translatePlane 41 (P 794)) 644 :=
    move_member_to_label I D E (P 794) 41 603 644 v3 (by decide)
  have v12 : I.member (P 33) 644 := planes ▸ v11
  exact A.outside_33_644 v12

theorem not_41_1921 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 41 ≠ 1921 := by
  intro tested
  have v0 : I.member (I.translatePlane 101 (P 33)) 120 :=
    move_member_to_label I D E (P 33) 101 49 120 A.inside_33_49 (by decide)
  have v1 : I.member (I.translatePlane 101 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 101 172 0 A.inside_33_172 (by decide)
  have v2 : I.member (I.translatePlane 101 (P 33)) 487 :=
    move_member_to_label I D E (P 33) 101 659 487 A.inside_33_659 (by decide)
  have v3 : I.member (P 33) 1910 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 0 1910 41 1921 A.inside_33_41 tested (by decide)).mp A.inside_33_0
  have v4 : I.member (I.translatePlane 101 (P 33)) 1738 :=
    move_member_to_label I D E (P 33) 101 1910 1738 v3 (by decide)
  have v5 : I.member (P 321) 1636 :=
    (NativeBinary.line_membership_iff I D C E (P 321) 566 487 1636 41 1921 A.inside_321_566 tested (by decide)).mp A.inside_321_487
  have v6 : I.member (P 321) 1738 :=
    (NativeBinary.line_membership_iff I D C E (P 321) 1636 1620 1738 16 377 v5 A.signed_16 (by decide)).mp A.inside_321_1620
  have planes : (I.translatePlane 101 (P 33)) = (P 321) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 101 (P 33)) (P 321) 120 0 487 1738 v0 v1 v2 v4 A.inside_321_120 A.inside_321_0 A.inside_321_487 v6 (by decide)
  have v7 : I.member (I.translatePlane 101 (P 33)) 101 :=
    move_member_to_label I D E (P 33) 101 0 101 A.inside_33_0 (by decide)
  have v8 : I.member (P 321) 101 := planes ▸ v7
  exact A.outside_321_101 v8

theorem not_49_320 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 49 ≠ 320 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 49 271 49 320 258 271 tested (by decide)
  have v0 : I.member (I.translatePlane 45 (P 33)) 45 :=
    move_member_to_label I D E (P 33) 45 0 45 A.inside_33_0 (by decide)
  have v1 : I.member (I.translatePlane 45 (P 33)) 190 :=
    move_member_to_label I D E (P 33) 45 172 190 A.inside_33_172 (by decide)
  have v2 : I.member (I.translatePlane 45 (P 33)) 302 :=
    move_member_to_label I D E (P 33) 45 284 302 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 711 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 711 258 320 A.inside_33_652 sideA (by decide)).mp A.inside_33_172
  have v4 : I.member (P 33) 21 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 711 659 21 29 392 v3 A.signed_29 (by decide)).mp A.inside_33_659
  have v5 : I.member (P 33) 742 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 21 41 742 47 765 v4 A.signed_47 (by decide)).mp A.inside_33_41
  have v6 : I.member (I.translatePlane 45 (P 33)) 760 :=
    move_member_to_label I D E (P 33) 45 742 760 v5 (by decide)
  have v7 : I.member (P 45) 531 :=
    (NativeBinary.line_membership_iff I D C E (P 45) 282 263 531 49 320 A.inside_45_282 tested (by decide)).mp A.inside_45_263
  have v8 : I.member (P 45) 515 :=
    (NativeBinary.line_membership_iff I D C E (P 45) 531 45 515 243 254 v7 A.signed_243 (by decide)).mp A.inside_45_45
  have v9 : I.member (P 45) 66 :=
    (NativeBinary.line_membership_iff I D C E (P 45) 515 190 66 407 687 v8 A.signed_407 (by decide)).mp A.inside_45_190
  have v10 : I.member (P 45) 768 :=
    (NativeBinary.line_membership_iff I D C E (P 45) 66 282 768 297 999 v9 A.signed_297 (by decide)).mp A.inside_45_282
  have v11 : I.member (P 45) 760 :=
    (NativeBinary.line_membership_iff I D C E (P 45) 768 1003 760 262 254 v10 A.signed_262 (by decide)).mp A.inside_45_1003
  have planes : (I.translatePlane 45 (P 33)) = (P 45) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 45 (P 33)) (P 45) 45 190 302 760 v0 v1 v2 v6 A.inside_45_45 A.inside_45_190 A.inside_45_302 v11 (by decide)
  have v12 : I.member (I.translatePlane 45 (P 33)) 39 :=
    move_member_to_label I D E (P 33) 45 21 39 v4 (by decide)
  have v13 : I.member (P 45) 39 := planes ▸ v12
  exact A.outside_45_39 v13

theorem not_49_583 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 49 ≠ 583 := by
  intro tested
  have v0 : I.member (I.translatePlane 49 (P 268)) 49 :=
    move_member_to_label I D E (P 268) 49 0 49 A.inside_268_0 (by decide)
  have v1 : I.member (I.translatePlane 49 (P 268)) 172 :=
    move_member_to_label I D E (P 268) 49 240 172 A.inside_268_240 (by decide)
  have v2 : I.member (I.translatePlane 49 (P 268)) 659 :=
    move_member_to_label I D E (P 268) 49 727 659 A.inside_268_727 (by decide)
  have v3 : I.member (P 268) 578 :=
    (NativeBinary.line_membership_iff I D C E (P 268) 63 53 578 49 583 A.inside_268_63 tested (by decide)).mp A.inside_268_53
  have v4 : I.member (P 268) 251 :=
    (NativeBinary.line_membership_iff I D C E (P 268) 578 299 251 360 393 v3 A.signed_360 (by decide)).mp A.inside_268_299
  have v5 : I.member (I.translatePlane 49 (P 268)) 288 :=
    move_member_to_label I D E (P 268) 49 251 288 v4 (by decide)
  have v6 : I.member (P 33) 642 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 642 49 583 A.inside_33_49 tested (by decide)).mp A.inside_33_0
  have v7 : I.member (P 33) 288 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 642 284 288 361 377 v6 A.signed_361 (by decide)).mp A.inside_33_284
  have planes : (I.translatePlane 49 (P 268)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 49 (P 268)) (P 33) 49 172 659 288 v0 v1 v2 v5 A.inside_33_49 A.inside_33_172 A.inside_33_659 v7 (by decide)
  have v8 : I.member (I.translatePlane 49 (P 268)) 597 :=
    move_member_to_label I D E (P 268) 49 578 597 v3 (by decide)
  have v9 : I.member (P 33) 597 := planes ▸ v8
  have v10 : I.member (P 33) 131 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 597 642 131 45 281 v9 A.signed_45 (by decide)).mp v6
  have v11 : I.member (P 33) 32 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 131 49 32 82 92 v10 A.signed_82 (by decide)).mp A.inside_33_49
  have v12 : I.member (I.translatePlane 49 (P 268)) 4 :=
    move_member_to_label I D E (P 268) 49 63 4 A.inside_268_63 (by decide)
  have v13 : I.member (P 33) 4 := planes ▸ v12
  have v14 : I.member (P 33) 84 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 32 4 84 28 108 v11 A.signed_28 (by decide)).mp v13
  exact A.outside_33_84 v14

theorem not_49_653 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 49 ≠ 653 := by
  intro tested
  have v0 : I.member (I.translatePlane 288 (P 33)) 302 :=
    move_member_to_label I D E (P 33) 288 41 302 A.inside_33_41 (by decide)
  have v1 : I.member (I.translatePlane 288 (P 33)) 310 :=
    move_member_to_label I D E (P 33) 288 49 310 A.inside_33_49 (by decide)
  have v2 : I.member (I.translatePlane 288 (P 33)) 545 :=
    move_member_to_label I D E (P 33) 288 284 545 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 712 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 712 49 653 A.inside_33_49 tested (by decide)).mp A.inside_33_0
  have v4 : I.member (P 33) 549 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 712 659 549 28 108 v3 A.signed_28 (by decide)).mp A.inside_33_659
  have v5 : I.member (I.translatePlane 288 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 288 549 0 v4 (by decide)
  have v6 : I.member (P 45) 216 :=
    (NativeBinary.line_membership_iff I D C E (P 45) 282 263 216 49 653 A.inside_45_282 tested (by decide)).mp A.inside_45_263
  have v7 : I.member (P 45) 310 :=
    (NativeBinary.line_membership_iff I D C E (P 45) 216 190 310 29 392 v6 A.signed_29 (by decide)).mp A.inside_45_190
  have v8 : I.member (P 45) 545 :=
    (NativeBinary.line_membership_iff I D C E (P 45) 310 302 545 11 254 v7 A.signed_11 (by decide)).mp A.inside_45_302
  have planes : (I.translatePlane 288 (P 33)) = (P 45) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 288 (P 33)) (P 45) 302 310 545 0 v0 v1 v2 v5 A.inside_45_302 v7 v8 A.inside_45_0 (by decide)
  have v9 : I.member (I.translatePlane 288 (P 33)) 288 :=
    move_member_to_label I D E (P 33) 288 0 288 A.inside_33_0 (by decide)
  have v10 : I.member (P 45) 288 := planes ▸ v9
  exact A.outside_45_288 v10

theorem not_49_1033 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 49 ≠ 1033 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 49 1011 49 1033 992 1011 tested (by decide)
  have v0 : I.member (I.translatePlane 178 (P 1)) 49 :=
    move_member_to_label I D E (P 1) 178 123 49 A.inside_1_123 (by decide)
  have v1 : I.member (I.translatePlane 178 (P 1)) 172 :=
    move_member_to_label I D E (P 1) 178 3 172 A.inside_1_3 (by decide)
  have v2 : I.member (I.translatePlane 178 (P 1)) 659 :=
    move_member_to_label I D E (P 1) 178 490 659 A.inside_1_490 (by decide)
  have v3 : I.member (P 1) 1791 :=
    (NativeBinary.line_membership_iff I D C E (P 1) 1862 569 1791 1011 1033 A.inside_1_1862 sideB (by decide)).mp A.inside_1_569
  have v4 : I.member (P 1) 1456 :=
    (NativeBinary.line_membership_iff I D C E (P 1) 1791 1864 1456 100 1925 v3 A.signed_100 (by decide)).mp A.inside_1_1864
  have v5 : I.member (P 1) 1498 :=
    (NativeBinary.line_membership_iff I D C E (P 1) 1456 0 1498 1456 650 v4 A.signed_1456 (by decide)).mp A.inside_1_0
  have v6 : I.member (P 1) 1055 :=
    (NativeBinary.line_membership_iff I D C E (P 1) 1498 1862 1055 364 2108 v5 A.signed_364 (by decide)).mp A.inside_1_1862
  have v7 : I.member (P 1) 353 :=
    (NativeBinary.line_membership_iff I D C E (P 1) 1055 569 353 1215 999 v6 A.signed_1215 (by decide)).mp A.inside_1_569
  have v8 : I.member (I.translatePlane 178 (P 1)) 285 :=
    move_member_to_label I D E (P 1) 178 353 285 v7 (by decide)
  have v9 : I.member (P 33) 1011 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 1011 49 1033 A.inside_33_49 tested (by decide)).mp A.inside_33_0
  have v10 : I.member (P 33) 285 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1011 284 285 730 734 v9 A.signed_730 (by decide)).mp A.inside_33_284
  have planes : (I.translatePlane 178 (P 1)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 178 (P 1)) (P 33) 49 172 659 285 v0 v1 v2 v8 A.inside_33_49 A.inside_33_172 A.inside_33_659 v10 (by decide)
  have v11 : I.member (I.translatePlane 178 (P 1)) 987 :=
    move_member_to_label I D E (P 1) 178 1055 987 v6 (by decide)
  have v12 : I.member (P 33) 987 := planes ▸ v11
  have v13 : I.member (P 33) 1347 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 987 1011 1347 33 393 v12 A.signed_33 (by decide)).mp v9
  exact A.outside_33_1347 v13

theorem not_49_1194 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 49 ≠ 1194 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 49 1175 49 1194 1153 1175 tested (by decide)
  have v0 : I.member (I.translatePlane 1620 (P 33)) 1549 :=
    move_member_to_label I D E (P 33) 1620 172 1549 A.inside_33_172 (by decide)
  have v1 : I.member (P 33) 1175 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 1175 49 1194 A.inside_33_49 tested (by decide)).mp A.inside_33_0
  have v2 : I.member (I.translatePlane 1620 (P 33)) 365 :=
    move_member_to_label I D E (P 33) 1620 1175 365 v1 (by decide)
  have v3 : I.member (P 33) 446 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1175 284 446 891 810 v1 A.signed_891 (by decide)).mp A.inside_33_284
  have v4 : I.member (P 33) 931 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 446 41 931 405 1055 v3 A.signed_405 (by decide)).mp A.inside_33_41
  have v5 : I.member (I.translatePlane 1620 (P 33)) 121 :=
    move_member_to_label I D E (P 33) 1620 931 121 v4 (by decide)
  have v6 : I.member (P 33) 1659 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 931 1175 1659 244 972 v4 A.signed_244 (by decide)).mp v1
  have v7 : I.member (I.translatePlane 1620 (P 33)) 849 :=
    move_member_to_label I D E (P 33) 1620 1659 849 v6 (by decide)
  have v8 : I.member (P 360) 1549 :=
    (NativeBinary.line_membership_iff I D C E (P 360) 1617 245 1549 1175 1194 A.inside_360_1617 sideB (by decide)).mp A.inside_360_245
  have planes : (I.translatePlane 1620 (P 33)) = (P 360) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 1620 (P 33)) (P 360) 1549 365 121 849 v0 v2 v5 v7 v8 A.inside_360_365 A.inside_360_121 A.inside_360_849 (by decide)
  have v9 : I.member (I.translatePlane 1620 (P 33)) 1620 :=
    move_member_to_label I D E (P 33) 1620 0 1620 A.inside_33_0 (by decide)
  have v10 : I.member (P 360) 1620 := planes ▸ v9
  exact A.outside_360_1620 v10

theorem not_49_1415 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 49 ≠ 1415 := by
  intro tested
  have v0 : I.member (I.translatePlane 565 (P 33)) 565 :=
    move_member_to_label I D E (P 33) 565 0 565 A.inside_33_0 (by decide)
  have v1 : I.member (I.translatePlane 565 (P 33)) 710 :=
    move_member_to_label I D E (P 33) 565 172 710 A.inside_33_172 (by decide)
  have v2 : I.member (I.translatePlane 565 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 565 284 0 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 1402 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 1402 49 1415 A.inside_33_49 tested (by decide)).mp A.inside_33_0
  have v4 : I.member (P 33) 1437 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1402 41 1437 1445 1788 v3 A.signed_1445 (by decide)).mp A.inside_33_41
  have v5 : I.member (P 33) 1346 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1437 659 1346 808 1621 v4 A.signed_808 (by decide)).mp A.inside_33_659
  have v6 : I.member (I.translatePlane 565 (P 33)) 1062 :=
    move_member_to_label I D E (P 33) 565 1346 1062 v5 (by decide)
  have v7 : I.member (P 164) 1434 :=
    (NativeBinary.line_membership_iff I D C E (P 164) 71 0 1434 49 1415 A.inside_164_71 tested (by decide)).mp A.inside_164_0
  have v8 : I.member (P 164) 710 :=
    (NativeBinary.line_membership_iff I D C E (P 164) 1434 16 710 1457 1095 v7 A.signed_1457 (by decide)).mp A.inside_164_16
  have v9 : I.member (P 164) 565 :=
    (NativeBinary.line_membership_iff I D C E (P 164) 710 0 565 355 453 v8 A.signed_355 (by decide)).mp A.inside_164_0
  have planes : (I.translatePlane 565 (P 33)) = (P 164) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 565 (P 33)) (P 164) 565 710 0 1062 v0 v1 v2 v6 v9 v8 A.inside_164_0 A.inside_164_1062 (by decide)
  have v10 : I.member (I.translatePlane 565 (P 33)) 486 :=
    move_member_to_label I D E (P 33) 565 41 486 A.inside_33_41 (by decide)
  have v11 : I.member (P 164) 486 := planes ▸ v10
  exact A.outside_164_486 v11

theorem not_90_660 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 90 ≠ 660 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 90 570 90 660 258 411 tested (by decide)
  have v0 : I.member (P 272) 570 :=
    (NativeBinary.line_membership_iff I D C E (P 272) 90 0 570 90 660 A.inside_272_90 tested (by decide)).mp A.inside_272_0
  have v1 : I.member (P 272) 649 :=
    (NativeBinary.line_membership_iff I D C E (P 272) 570 83 649 251 327 v0 A.signed_251 (by decide)).mp A.inside_272_83
  have v2 : I.member (P 272) 39 :=
    (NativeBinary.line_membership_iff I D C E (P 272) 649 162 39 245 607 v1 A.signed_245 (by decide)).mp A.inside_272_162
  have v3 : I.member (I.translatePlane 10 (P 272)) 49 :=
    move_member_to_label I D E (P 272) 10 39 49 v2 (by decide)
  have v4 : I.member (I.translatePlane 10 (P 272)) 172 :=
    move_member_to_label I D E (P 272) 10 162 172 A.inside_272_162 (by decide)
  have v5 : I.member (I.translatePlane 10 (P 272)) 659 :=
    move_member_to_label I D E (P 272) 10 649 659 v1 (by decide)
  have v6 : I.member (I.translatePlane 10 (P 272)) 10 :=
    move_member_to_label I D E (P 272) 10 0 10 A.inside_272_0 (by decide)
  have v7 : I.member (P 33) 82 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 82 258 660 A.inside_33_652 sideA (by decide)).mp A.inside_33_172
  have v8 : I.member (P 33) 10 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 82 0 10 82 92 v7 A.signed_82 (by decide)).mp A.inside_33_0
  have planes : (I.translatePlane 10 (P 272)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 10 (P 272)) (P 33) 49 172 659 10 v3 v4 v5 v6 A.inside_33_49 A.inside_33_172 A.inside_33_659 v8 (by decide)
  have v9 : I.member (I.translatePlane 10 (P 272)) 90 :=
    move_member_to_label I D E (P 272) 10 83 90 A.inside_272_83 (by decide)
  have v10 : I.member (P 33) 90 := planes ▸ v9
  have v11 : I.member (P 33) 570 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 90 0 570 90 660 v10 tested (by decide)).mp A.inside_33_0
  have v12 : I.member (P 33) 1698 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 570 82 1698 250 2098 v11 A.signed_250 (by decide)).mp v7
  have v13 : I.member (I.translatePlane 10 (P 272)) 100 :=
    move_member_to_label I D E (P 272) 10 90 100 A.inside_272_90 (by decide)
  have v14 : I.member (P 33) 100 := planes ▸ v13
  have v15 : I.member (P 33) 1933 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 100 82 1933 9 1842 v14 A.signed_9 (by decide)).mp v7
  have v16 : I.member (P 33) 1690 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1698 1933 1690 262 254 v12 A.signed_262 (by decide)).mp v15
  have v17 : I.member (P 33) 1852 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 100 0 1852 100 1925 v14 A.signed_100 (by decide)).mp A.inside_33_0
  have v18 : I.member (P 33) 150 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1690 1852 150 405 1055 v16 A.signed_405 (by decide)).mp v17
  exact A.outside_33_150 v18

theorem not_116_352 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 116 ≠ 352 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 116 248 116 352 465 248 tested (by decide)
  have v0 : I.member (I.translatePlane 36 (P 162)) 41 :=
    move_member_to_label I D E (P 162) 36 5 41 A.inside_162_5 (by decide)
  have v1 : I.member (P 162) 248 :=
    (NativeBinary.line_membership_iff I D C E (P 162) 116 0 248 116 352 A.inside_162_116 tested (by decide)).mp A.inside_162_0
  have v2 : I.member (P 162) 13 :=
    (NativeBinary.line_membership_iff I D C E (P 162) 248 5 13 243 254 v1 A.signed_243 (by decide)).mp A.inside_162_5
  have v3 : I.member (I.translatePlane 36 (P 162)) 49 :=
    move_member_to_label I D E (P 162) 36 13 49 v2 (by decide)
  have v4 : I.member (I.translatePlane 36 (P 162)) 284 :=
    move_member_to_label I D E (P 162) 36 248 284 v1 (by decide)
  have v5 : I.member (I.translatePlane 36 (P 162)) 17 :=
    move_member_to_label I D E (P 162) 36 62 17 A.inside_162_62 (by decide)
  have v6 : I.member (P 33) 420 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 420 465 352 A.inside_33_659 sideA (by decide)).mp A.inside_33_284
  have v7 : I.member (P 33) 17 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 420 172 17 251 327 v6 A.signed_251 (by decide)).mp A.inside_33_172
  have planes : (I.translatePlane 36 (P 162)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 36 (P 162)) (P 33) 41 49 284 17 v0 v3 v4 v5 A.inside_33_41 A.inside_33_49 A.inside_33_284 v7 (by decide)
  have v8 : I.member (I.translatePlane 36 (P 162)) 36 :=
    move_member_to_label I D E (P 162) 36 0 36 A.inside_162_0 (by decide)
  have v9 : I.member (P 33) 36 := planes ▸ v8
  have v10 : I.member (P 33) 175 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 36 420 175 465 352 v9 sideA (by decide)).mp v6
  have v11 : I.member (P 33) 529 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 175 659 529 248 352 v10 sideB (by decide)).mp A.inside_33_659
  exact A.outside_33_529 v11

theorem not_123_626 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 123 ≠ 626 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 123 539 123 626 343 310 tested (by decide)
  have v0 : I.member (I.translatePlane 79 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 79 41 0 A.inside_33_41 (by decide)
  have v1 : I.member (I.translatePlane 79 (P 33)) 11 :=
    move_member_to_label I D E (P 33) 79 49 11 A.inside_33_49 (by decide)
  have v2 : I.member (I.translatePlane 79 (P 33)) 243 :=
    move_member_to_label I D E (P 33) 79 284 243 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 237 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 237 343 626 A.inside_33_659 sideA (by decide)).mp A.inside_33_0
  have v4 : I.member (P 33) 212 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 237 49 212 136 108 v3 A.signed_136 (by decide)).mp A.inside_33_49
  have v5 : I.member (P 33) 603 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 212 659 603 282 472 v4 A.signed_282 (by decide)).mp A.inside_33_659
  have v6 : I.member (P 33) 632 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 603 237 632 363 392 v5 A.signed_363 (by decide)).mp v3
  have v7 : I.member (I.translatePlane 79 (P 33)) 600 :=
    move_member_to_label I D E (P 33) 79 632 600 v6 (by decide)
  have v8 : I.member (P 13) 292 :=
    (NativeBinary.line_membership_iff I D C E (P 13) 379 63 292 343 626 A.inside_13_379 sideA (by decide)).mp A.inside_13_63
  have v9 : I.member (P 13) 600 :=
    (NativeBinary.line_membership_iff I D C E (P 13) 292 345 600 137 472 v8 A.signed_137 (by decide)).mp A.inside_13_345
  have planes : (I.translatePlane 79 (P 33)) = (P 13) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 79 (P 33)) (P 13) 0 11 243 600 v0 v1 v2 v7 A.inside_13_0 A.inside_13_11 A.inside_13_243 v9 (by decide)
  have v10 : I.member (I.translatePlane 79 (P 33)) 79 :=
    move_member_to_label I D E (P 33) 79 0 79 A.inside_33_0 (by decide)
  have v11 : I.member (P 13) 79 := planes ▸ v10
  exact A.outside_13_79 v11

theorem not_129_445 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 129 ≠ 445 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 129 343 129 445 304 343 tested (by decide)
  have v0 : I.member (I.translatePlane 41 (P 2078)) 41 :=
    move_member_to_label I D E (P 2078) 41 0 41 A.inside_2078_0 (by decide)
  have v1 : I.member (I.translatePlane 41 (P 2078)) 652 :=
    move_member_to_label I D E (P 2078) 41 722 652 A.inside_2078_722 (by decide)
  have v2 : I.member (I.translatePlane 41 (P 2078)) 659 :=
    move_member_to_label I D E (P 2078) 41 708 659 A.inside_2078_708 (by decide)
  have v3 : I.member (P 2078) 395 :=
    (NativeBinary.line_membership_iff I D C E (P 2078) 708 407 395 304 445 A.inside_2078_708 sideA (by decide)).mp A.inside_2078_407
  have v4 : I.member (P 2078) 362 :=
    (NativeBinary.line_membership_iff I D C E (P 2078) 395 722 362 336 393 v3 A.signed_336 (by decide)).mp A.inside_2078_722
  have v5 : I.member (P 2078) 522 :=
    (NativeBinary.line_membership_iff I D C E (P 2078) 362 283 522 88 327 v4 A.signed_88 (by decide)).mp A.inside_2078_283
  have v6 : I.member (I.translatePlane 41 (P 2078)) 563 :=
    move_member_to_label I D E (P 2078) 41 522 563 v5 (by decide)
  have v7 : I.member (P 33) 518 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 518 343 445 A.inside_33_659 sideB (by decide)).mp A.inside_33_0
  have v8 : I.member (P 33) 563 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 518 49 563 263 281 v7 A.signed_263 (by decide)).mp A.inside_33_49
  have planes : (I.translatePlane 41 (P 2078)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 41 (P 2078)) (P 33) 41 652 659 563 v0 v1 v2 v6 A.inside_33_41 A.inside_33_652 A.inside_33_659 v8 (by decide)
  have v9 : I.member (I.translatePlane 41 (P 2078)) 343 :=
    move_member_to_label I D E (P 2078) 41 395 343 v3 (by decide)
  have v10 : I.member (P 33) 343 := planes ▸ v9
  exact A.outside_33_343 v10

theorem not_248_220 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 248 ≠ 220 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 248 704 248 220 465 352 tested (by decide)
  have v0 : I.member (I.translatePlane 17 (P 989)) 49 :=
    move_member_to_label I D E (P 989) 17 44 49 A.inside_989_44 (by decide)
  have v1 : I.member (I.translatePlane 17 (P 989)) 172 :=
    move_member_to_label I D E (P 989) 17 167 172 A.inside_989_167 (by decide)
  have v2 : I.member (I.translatePlane 17 (P 989)) 659 :=
    move_member_to_label I D E (P 989) 17 651 659 A.inside_989_651 (by decide)
  have v3 : I.member (P 989) 135 :=
    (NativeBinary.line_membership_iff I D C E (P 989) 651 406 135 248 220 A.inside_989_651 tested (by decide)).mp A.inside_989_406
  have v4 : I.member (P 989) 58 :=
    (NativeBinary.line_membership_iff I D C E (P 989) 135 0 58 135 112 v3 A.signed_135 (by decide)).mp A.inside_989_0
  have v5 : I.member (I.translatePlane 17 (P 989)) 63 :=
    move_member_to_label I D E (P 989) 17 58 63 v4 (by decide)
  have v6 : I.member (P 33) 36 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 36 465 220 A.inside_33_659 sideA (by decide)).mp A.inside_33_284
  have v7 : I.member (P 33) 63 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 36 41 63 5 32 v6 A.signed_5 (by decide)).mp A.inside_33_41
  have planes : (I.translatePlane 17 (P 989)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 17 (P 989)) (P 33) 49 172 659 63 v0 v1 v2 v5 A.inside_33_49 A.inside_33_172 A.inside_33_659 v7 (by decide)
  have v8 : I.member (I.translatePlane 17 (P 989)) 420 :=
    move_member_to_label I D E (P 989) 17 406 420 A.inside_989_406 (by decide)
  have v9 : I.member (P 33) 420 := planes ▸ v8
  have v10 : I.member (P 33) 529 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 420 36 529 465 220 v9 sideA (by decide)).mp v6
  exact A.outside_33_529 v10

theorem not_258_1339 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 258 ≠ 1339 := by
  intro tested
  have v0 : I.member (I.translatePlane 330 (P 33)) 605 :=
    move_member_to_label I D E (P 33) 330 284 605 A.inside_33_284 (by decide)
  have v1 : I.member (I.translatePlane 330 (P 33)) 17 :=
    move_member_to_label I D E (P 33) 330 659 17 A.inside_33_659 (by decide)
  have v2 : I.member (P 33) 761 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 761 258 1339 A.inside_33_652 tested (by decide)).mp A.inside_33_172
  have v3 : I.member (P 33) 33 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 761 41 33 747 742 v2 A.signed_747 (by decide)).mp A.inside_33_41
  have v4 : I.member (P 33) 1398 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 33 652 1398 356 1102 v3 A.signed_356 (by decide)).mp A.inside_33_652
  have v5 : I.member (P 33) 2125 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1398 761 2125 362 1095 v4 A.signed_362 (by decide)).mp v2
  have v6 : I.member (I.translatePlane 330 (P 33)) 1483 :=
    move_member_to_label I D E (P 33) 330 2125 1483 v5 (by decide)
  have v7 : I.member (P 33) 2142 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 2125 659 2142 748 765 v5 A.signed_748 (by decide)).mp A.inside_33_659
  have v8 : I.member (I.translatePlane 330 (P 33)) 1500 :=
    move_member_to_label I D E (P 33) 330 2142 1500 v7 (by decide)
  have v9 : I.member (P 58) 1081 :=
    (NativeBinary.line_membership_iff I D C E (P 58) 258 0 1081 258 1339 A.inside_58_258 tested (by decide)).mp A.inside_58_0
  have v10 : I.member (P 58) 1483 :=
    (NativeBinary.line_membership_iff I D C E (P 58) 1081 737 1483 356 1102 v9 A.signed_356 (by decide)).mp A.inside_58_737
  have v11 : I.member (P 58) 1500 :=
    (NativeBinary.line_membership_iff I D C E (P 58) 1483 17 1500 748 765 v10 A.signed_748 (by decide)).mp A.inside_58_17
  have planes : (I.translatePlane 330 (P 33)) = (P 58) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 330 (P 33)) (P 58) 605 17 1483 1500 v0 v1 v6 v8 A.inside_58_605 A.inside_58_17 v10 v11 (by decide)
  have v12 : I.member (I.translatePlane 330 (P 33)) 330 :=
    move_member_to_label I D E (P 33) 330 0 330 A.inside_33_0 (by decide)
  have v13 : I.member (P 58) 330 := planes ▸ v12
  exact A.outside_58_330 v13

theorem not_280_199 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 280 ≠ 199 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 280 648 280 199 479 324 tested (by decide)
  have v0 : I.member (I.translatePlane 81 (P 33)) 365 :=
    move_member_to_label I D E (P 33) 81 284 365 A.inside_33_284 (by decide)
  have v1 : I.member (I.translatePlane 81 (P 33)) 490 :=
    move_member_to_label I D E (P 33) 81 652 490 A.inside_33_652 (by decide)
  have v2 : I.member (P 33) 4 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 4 479 199 A.inside_33_652 sideA (by decide)).mp A.inside_33_284
  have v3 : I.member (I.translatePlane 81 (P 33)) 85 :=
    move_member_to_label I D E (P 33) 81 4 85 v2 (by decide)
  have v4 : I.member (P 33) 264 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 4 49 264 45 281 v2 A.signed_45 (by decide)).mp A.inside_33_49
  have v5 : I.member (P 33) 63 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 264 172 63 338 472 v4 A.signed_338 (by decide)).mp A.inside_33_172
  have v6 : I.member (P 33) 36 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 63 41 36 34 32 v5 A.signed_34 (by decide)).mp A.inside_33_41
  have v7 : I.member (I.translatePlane 81 (P 33)) 117 :=
    move_member_to_label I D E (P 33) 81 36 117 v6 (by decide)
  have v8 : I.member (P 1723) 85 :=
    (NativeBinary.line_membership_iff I D C E (P 1723) 490 365 85 479 199 A.inside_1723_490 sideA (by decide)).mp A.inside_1723_365
  have v9 : I.member (P 1723) 117 :=
    (NativeBinary.line_membership_iff I D C E (P 1723) 569 245 117 324 199 A.inside_1723_569 sideB (by decide)).mp A.inside_1723_245
  have planes : (I.translatePlane 81 (P 33)) = (P 1723) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 81 (P 33)) (P 1723) 365 490 85 117 v0 v1 v3 v7 A.inside_1723_365 A.inside_1723_490 v8 v9 (by decide)
  have v10 : I.member (I.translatePlane 81 (P 33)) 81 :=
    move_member_to_label I D E (P 33) 81 0 81 A.inside_33_0 (by decide)
  have v11 : I.member (P 1723) 81 := planes ▸ v10
  exact A.outside_1723_81 v11

theorem not_313_107 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 313 ≠ 107 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 313 604 313 107 381 479 tested (by decide)
  have v0 : I.member (I.translatePlane 127 (P 33)) 149 :=
    move_member_to_label I D E (P 33) 127 49 149 A.inside_33_49 (by decide)
  have v1 : I.member (I.translatePlane 127 (P 33)) 29 :=
    move_member_to_label I D E (P 33) 127 172 29 A.inside_33_172 (by decide)
  have v2 : I.member (I.translatePlane 127 (P 33)) 513 :=
    move_member_to_label I D E (P 33) 127 659 513 A.inside_33_659 (by decide)
  have v3 : I.member (P 33) 227 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 227 479 107 A.inside_33_652 sideB (by decide)).mp A.inside_33_284
  have v4 : I.member (I.translatePlane 127 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 127 227 0 v3 (by decide)
  have v5 : I.member (P 1803) 388 :=
    (NativeBinary.line_membership_iff I D C E (P 1803) 513 16 388 313 107 A.inside_1803_513 tested (by decide)).mp A.inside_1803_16
  have v6 : I.member (P 1803) 363 :=
    (NativeBinary.line_membership_iff I D C E (P 1803) 388 361 363 27 32 v5 A.signed_27 (by decide)).mp A.inside_1803_361
  have v7 : I.member (P 1803) 29 :=
    (NativeBinary.line_membership_iff I D C E (P 1803) 363 0 29 363 392 v6 A.signed_363 (by decide)).mp A.inside_1803_0
  have v8 : I.member (P 1803) 149 :=
    (NativeBinary.line_membership_iff I D C E (P 1803) 29 513 149 245 607 v7 A.signed_245 (by decide)).mp A.inside_1803_513
  have planes : (I.translatePlane 127 (P 33)) = (P 1803) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 127 (P 33)) (P 1803) 149 29 513 0 v0 v1 v2 v4 v8 v7 A.inside_1803_513 A.inside_1803_0 (by decide)
  have v9 : I.member (I.translatePlane 127 (P 33)) 127 :=
    move_member_to_label I D E (P 33) 127 0 127 A.inside_33_0 (by decide)
  have v10 : I.member (P 1803) 127 := planes ▸ v9
  exact A.outside_1803_127 v10

theorem not_332_908 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 332 ≠ 908 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 332 1305 332 908 985 1305 tested (by decide)
  have v0 : I.member (I.translatePlane 1090 (P 33)) 1090 :=
    move_member_to_label I D E (P 33) 1090 0 1090 A.inside_33_0 (by decide)
  have v1 : I.member (I.translatePlane 1090 (P 33)) 770 :=
    move_member_to_label I D E (P 33) 1090 652 770 A.inside_33_652 (by decide)
  have v2 : I.member (P 33) 985 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 0 985 332 908 A.inside_33_652 tested (by decide)).mp A.inside_33_0
  have v3 : I.member (I.translatePlane 1090 (P 33)) 2075 :=
    move_member_to_label I D E (P 33) 1090 985 2075 v2 (by decide)
  have v4 : I.member (P 33) 264 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 985 284 264 785 765 v2 A.signed_785 (by decide)).mp A.inside_33_284
  have v5 : I.member (P 33) 63 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 264 172 63 338 472 v4 A.signed_338 (by decide)).mp A.inside_33_172
  have v6 : I.member (I.translatePlane 1090 (P 33)) 1072 :=
    move_member_to_label I D E (P 33) 1090 63 1072 v5 (by decide)
  have v7 : I.member (P 59) 1305 :=
    (NativeBinary.line_membership_iff I D C E (P 59) 332 0 1305 332 908 A.inside_59_332 tested (by decide)).mp A.inside_59_0
  have v8 : I.member (P 59) 1032 :=
    (NativeBinary.line_membership_iff I D C E (P 59) 1305 980 1032 337 392 v7 A.signed_337 (by decide)).mp A.inside_59_980
  have v9 : I.member (P 59) 2075 :=
    (NativeBinary.line_membership_iff I D C E (P 59) 1032 251 2075 784 349 v8 A.signed_784 (by decide)).mp A.inside_59_251
  have v10 : I.member (P 59) 770 :=
    (NativeBinary.line_membership_iff I D C E (P 59) 2075 1090 770 985 908 v9 sideA (by decide)).mp A.inside_59_1090
  have v11 : I.member (P 59) 1072 :=
    (NativeBinary.line_membership_iff I D C E (P 59) 1305 1090 1072 299 281 v7 A.signed_299 (by decide)).mp A.inside_59_1090
  have planes : (I.translatePlane 1090 (P 33)) = (P 59) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 1090 (P 33)) (P 59) 1090 770 2075 1072 v0 v1 v3 v6 A.inside_59_1090 v10 v9 v11 (by decide)
  have v12 : I.member (P 33) 4 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 264 49 4 299 281 v4 A.signed_299 (by decide)).mp A.inside_33_49
  have v13 : I.member (I.translatePlane 1090 (P 33)) 1094 :=
    move_member_to_label I D E (P 33) 1090 4 1094 v12 (by decide)
  have v14 : I.member (P 59) 1094 := planes ▸ v13
  exact A.outside_59_1094 v14

theorem not_332_1343 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 332 ≠ 1343 := by
  intro tested
  have v0 : I.member (I.translatePlane 356 (P 33)) 356 :=
    move_member_to_label I D E (P 33) 356 0 356 A.inside_33_0 (by decide)
  have v1 : I.member (I.translatePlane 356 (P 33)) 394 :=
    move_member_to_label I D E (P 33) 356 41 394 A.inside_33_41 (by decide)
  have v2 : I.member (I.translatePlane 356 (P 33)) 33 :=
    move_member_to_label I D E (P 33) 356 652 33 A.inside_33_652 (by decide)
  have v3 : I.member (I.translatePlane 356 (P 33)) 40 :=
    move_member_to_label I D E (P 33) 356 659 40 A.inside_33_659 (by decide)
  have v4 : I.member (P 404) 1044 :=
    (NativeBinary.line_membership_iff I D C E (P 404) 356 33 1044 332 1343 A.inside_404_356 tested (by decide)).mp A.inside_404_33
  have v5 : I.member (P 404) 367 :=
    (NativeBinary.line_membership_iff I D C E (P 404) 1044 749 367 298 2049 v4 A.signed_298 (by decide)).mp A.inside_404_749
  have v6 : I.member (P 404) 394 :=
    (NativeBinary.line_membership_iff I D C E (P 404) 367 360 394 5 32 v5 A.signed_5 (by decide)).mp A.inside_404_360
  have v7 : I.member (P 404) 40 :=
    (NativeBinary.line_membership_iff I D C E (P 404) 394 33 40 361 377 v6 A.signed_361 (by decide)).mp A.inside_404_33
  have planes : (I.translatePlane 356 (P 33)) = (P 404) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 356 (P 33)) (P 404) 356 394 33 40 v0 v1 v2 v3 A.inside_404_356 v6 A.inside_404_33 v7 (by decide)
  have v8 : I.member (P 404) 1297 :=
    (NativeBinary.line_membership_iff I D C E (P 404) 394 714 1297 332 1343 v6 tested (by decide)).mp A.inside_404_714
  have v9 : I.member (I.translatePlane 356 (P 33)) 282 :=
    move_member_to_label I D E (P 33) 356 172 282 A.inside_33_172 (by decide)
  have v10 : I.member (P 404) 282 := planes ▸ v9
  have v11 : I.member (P 404) 1823 :=
    (NativeBinary.line_membership_iff I D C E (P 404) 1297 282 1823 1132 483 v8 A.signed_1132 (by decide)).mp v10
  exact A.outside_404_1823 v11

theorem not_343_1012 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 343 ≠ 1012 := by
  intro tested
  have v0 : I.member (I.translatePlane 1256 (P 33)) 1294 :=
    move_member_to_label I D E (P 33) 1256 41 1294 A.inside_33_41 (by decide)
  have v1 : I.member (I.translatePlane 1256 (P 33)) 1425 :=
    move_member_to_label I D E (P 33) 1256 172 1425 A.inside_33_172 (by decide)
  have v2 : I.member (P 33) 1328 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 1328 343 1012 A.inside_33_659 tested (by decide)).mp A.inside_33_0
  have v3 : I.member (I.translatePlane 1256 (P 33)) 1852 :=
    move_member_to_label I D E (P 33) 1256 1328 1852 v2 (by decide)
  have v4 : I.member (P 33) 1371 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1328 172 1371 1426 1788 v2 A.signed_1426 (by decide)).mp A.inside_33_172
  have v5 : I.member (I.translatePlane 1256 (P 33)) 1790 :=
    move_member_to_label I D E (P 33) 1256 1371 1790 v4 (by decide)
  have v6 : I.member (P 1611) 1425 :=
    (NativeBinary.line_membership_iff I D C E (P 1611) 486 100 1425 343 1012 A.inside_1611_486 tested (by decide)).mp A.inside_1611_100
  have v7 : I.member (P 1611) 1416 :=
    (NativeBinary.line_membership_iff I D C E (P 1611) 1425 0 1416 1425 1842 v6 A.signed_1425 (by decide)).mp A.inside_1611_0
  have v8 : I.member (P 1611) 1294 :=
    (NativeBinary.line_membership_iff I D C E (P 1611) 1416 486 1294 930 1621 v7 A.signed_930 (by decide)).mp A.inside_1611_486
  have v9 : I.member (P 1611) 1790 :=
    (NativeBinary.line_membership_iff I D C E (P 1611) 1425 1852 1790 1426 1788 v6 A.signed_1426 (by decide)).mp A.inside_1611_1852
  have planes : (I.translatePlane 1256 (P 33)) = (P 1611) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 1256 (P 33)) (P 1611) 1294 1425 1852 1790 v0 v1 v3 v5 v8 v6 A.inside_1611_1852 v9 (by decide)
  have v10 : I.member (I.translatePlane 1256 (P 33)) 1275 :=
    move_member_to_label I D E (P 33) 1256 49 1275 A.inside_33_49 (by decide)
  have v11 : I.member (P 1611) 1275 := planes ▸ v10
  exact A.outside_1611_1275 v11

theorem not_343_1406 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 343 ≠ 1406 := by
  intro tested
  have v0 : I.member (I.translatePlane 79 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 79 41 0 A.inside_33_41 (by decide)
  have v1 : I.member (I.translatePlane 79 (P 33)) 11 :=
    move_member_to_label I D E (P 33) 79 49 11 A.inside_33_49 (by decide)
  have v2 : I.member (I.translatePlane 79 (P 33)) 243 :=
    move_member_to_label I D E (P 33) 79 284 243 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 774 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 774 343 1406 A.inside_33_659 tested (by decide)).mp A.inside_33_0
  have v4 : I.member (P 33) 27 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 774 49 27 737 742 v3 A.signed_737 (by decide)).mp A.inside_33_49
  have v5 : I.member (P 33) 5 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 27 0 5 27 32 v4 A.signed_27 (by decide)).mp A.inside_33_0
  have v6 : I.member (P 33) 750 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 5 49 750 47 765 v5 A.signed_47 (by decide)).mp A.inside_33_49
  have v7 : I.member (P 33) 1083 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 750 774 1083 33 393 v6 A.signed_33 (by decide)).mp v3
  have v8 : I.member (I.translatePlane 79 (P 33)) 1072 :=
    move_member_to_label I D E (P 33) 79 1083 1072 v7 (by decide)
  have v9 : I.member (P 13) 1072 :=
    (NativeBinary.line_membership_iff I D C E (P 13) 379 63 1072 343 1406 A.inside_13_379 tested (by decide)).mp A.inside_13_63
  have planes : (I.translatePlane 79 (P 33)) = (P 13) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 79 (P 33)) (P 13) 0 11 243 1072 v0 v1 v2 v8 A.inside_13_0 A.inside_13_11 A.inside_13_243 v9 (by decide)
  have v10 : I.member (I.translatePlane 79 (P 33)) 79 :=
    move_member_to_label I D E (P 33) 79 0 79 A.inside_33_0 (by decide)
  have v11 : I.member (P 13) 79 := planes ▸ v10
  exact A.outside_13_79 v11

theorem not_465_905 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 465 ≠ 905 := by
  intro tested
  have v0 : I.member (I.translatePlane 465 (P 33)) 659 :=
    move_member_to_label I D E (P 33) 465 284 659 A.inside_33_284 (by decide)
  have v1 : I.member (I.translatePlane 465 (P 33)) 136 :=
    move_member_to_label I D E (P 33) 465 652 136 A.inside_33_652 (by decide)
  have v2 : I.member (P 33) 802 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 802 465 905 A.inside_33_659 tested (by decide)).mp A.inside_33_284
  have v3 : I.member (P 33) 1500 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 802 652 1500 1131 650 v2 A.signed_1131 (by decide)).mp A.inside_33_652
  have v4 : I.member (P 33) 1508 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1500 41 1508 737 742 v3 A.signed_737 (by decide)).mp A.inside_33_41
  have v5 : I.member (P 33) 1749 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1508 49 1749 731 972 v4 A.signed_731 (by decide)).mp A.inside_33_49
  have v6 : I.member (I.translatePlane 465 (P 33)) 2124 :=
    move_member_to_label I D E (P 33) 465 1749 2124 v5 (by decide)
  have v7 : I.member (P 33) 2105 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1749 284 2105 749 1102 v5 A.signed_749 (by decide)).mp A.inside_33_284
  have v8 : I.member (I.translatePlane 465 (P 33)) 1508 :=
    move_member_to_label I D E (P 33) 465 2105 1508 v7 (by decide)
  have v9 : I.member (P 33) 802 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 802 465 905 A.inside_33_659 tested (by decide)).mp A.inside_33_284
  have v10 : I.member (P 33) 1500 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 802 652 1500 1131 650 v9 A.signed_1131 (by decide)).mp A.inside_33_652
  have v11 : I.member (P 33) 1508 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1500 41 1508 737 742 v10 A.signed_737 (by decide)).mp A.inside_33_41
  have v12 : I.member (P 33) 2124 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1508 659 2124 1455 1102 v11 A.signed_1455 (by decide)).mp A.inside_33_659
  have v13 : I.member (P 33) 1749 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1508 49 1749 731 972 v11 A.signed_731 (by decide)).mp A.inside_33_49
  have v14 : I.member (P 33) 56 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 2124 1749 56 465 905 v12 tested (by decide)).mp v13
  have v15 : I.member (P 33) 136 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 56 0 136 28 108 v14 A.signed_28 (by decide)).mp A.inside_33_0
  have planes : (I.translatePlane 465 (P 33)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 465 (P 33)) (P 33) 659 136 2124 1508 v0 v1 v6 v8 A.inside_33_659 v15 v12 v11 (by decide)
  have v16 : I.member (P 33) 2124 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1508 659 2124 1455 1102 v4 A.signed_1455 (by decide)).mp A.inside_33_659
  have v17 : I.member (I.translatePlane 465 (P 33)) 1617 :=
    move_member_to_label I D E (P 33) 465 2124 1617 v16 (by decide)
  have v18 : I.member (P 33) 1617 := planes ▸ v17
  exact A.outside_33_1617 v18

theorem not_465_913 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 465 ≠ 913 := by
  intro tested
  have v0 : I.member (I.translatePlane 17 (P 33)) 17 :=
    move_member_to_label I D E (P 33) 17 0 17 A.inside_33_0 (by decide)
  have v1 : I.member (I.translatePlane 17 (P 33)) 657 :=
    move_member_to_label I D E (P 33) 17 652 657 A.inside_33_652 (by decide)
  have v2 : I.member (P 33) 783 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 783 465 913 A.inside_33_659 tested (by decide)).mp A.inside_33_284
  have v3 : I.member (I.translatePlane 17 (P 33)) 800 :=
    move_member_to_label I D E (P 33) 17 783 800 v2 (by decide)
  have v4 : I.member (P 33) 297 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 783 0 297 783 999 v2 A.signed_783 (by decide)).mp A.inside_33_0
  have v5 : I.member (I.translatePlane 17 (P 33)) 314 :=
    move_member_to_label I D E (P 33) 17 297 314 v4 (by decide)
  have v6 : I.member (P 58) 1113 :=
    (NativeBinary.line_membership_iff I D C E (P 58) 605 17 1113 465 913 A.inside_58_605 tested (by decide)).mp A.inside_58_17
  have v7 : I.member (P 58) 1033 :=
    (NativeBinary.line_membership_iff I D C E (P 58) 1113 980 1033 136 108 v6 A.signed_136 (by decide)).mp A.inside_58_980
  have v8 : I.member (P 58) 800 :=
    (NativeBinary.line_membership_iff I D C E (P 58) 1033 737 800 299 281 v7 A.signed_299 (by decide)).mp A.inside_58_737
  have v9 : I.member (P 58) 314 :=
    (NativeBinary.line_membership_iff I D C E (P 58) 800 17 314 783 999 v8 A.signed_783 (by decide)).mp A.inside_58_17
  have v10 : I.member (P 58) 394 :=
    (NativeBinary.line_membership_iff I D C E (P 58) 314 258 394 28 108 v9 A.signed_28 (by decide)).mp A.inside_58_258
  have v11 : I.member (P 58) 657 :=
    (NativeBinary.line_membership_iff I D C E (P 58) 394 1113 657 749 1102 v10 A.signed_749 (by decide)).mp v6
  have planes : (I.translatePlane 17 (P 33)) = (P 58) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 17 (P 33)) (P 58) 17 657 800 314 v0 v1 v3 v5 A.inside_58_17 v11 v8 v9 (by decide)
  have v12 : I.member (I.translatePlane 17 (P 33)) 27 :=
    move_member_to_label I D E (P 33) 17 49 27 A.inside_33_49 (by decide)
  have v13 : I.member (P 58) 27 := planes ▸ v12
  exact A.outside_58_27 v13

theorem not_479_1316 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 479 ≠ 1316 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 479 1161 479 1316 793 1161 tested (by decide)
  have v0 : I.member (P 1638) 1278 :=
    (NativeBinary.line_membership_iff I D C E (P 1638) 488 360 1278 479 1316 A.inside_1638_488 tested (by decide)).mp A.inside_1638_360
  have v1 : I.member (P 1638) 134 :=
    (NativeBinary.line_membership_iff I D C E (P 1638) 1278 1216 134 46 1788 v0 A.signed_46 (by decide)).mp A.inside_1638_1216
  have v2 : I.member (I.translatePlane 229 (P 1638)) 0 :=
    move_member_to_label I D E (P 1638) 229 134 0 v1 (by decide)
  have v3 : I.member (I.translatePlane 229 (P 1638)) 172 :=
    move_member_to_label I D E (P 1638) 229 33 172 A.inside_1638_33 (by decide)
  have v4 : I.member (P 1638) 379 :=
    (NativeBinary.line_membership_iff I D C E (P 1638) 134 33 379 101 453 v1 A.signed_101 (by decide)).mp A.inside_1638_33
  have v5 : I.member (I.translatePlane 229 (P 1638)) 284 :=
    move_member_to_label I D E (P 1638) 229 379 284 v4 (by decide)
  have v6 : I.member (P 1638) 531 :=
    (NativeBinary.line_membership_iff I D C E (P 1638) 379 1216 531 1161 1316 v4 sideB (by decide)).mp A.inside_1638_1216
  have v7 : I.member (I.translatePlane 229 (P 1638)) 652 :=
    move_member_to_label I D E (P 1638) 229 531 652 v6 (by decide)
  have planes : (I.translatePlane 229 (P 1638)) = (P 33) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 229 (P 1638)) (P 33) 0 172 284 652 v2 v3 v5 v7 A.inside_33_0 A.inside_33_172 A.inside_33_284 A.inside_33_652 (by decide)
  have v8 : I.member (I.translatePlane 229 (P 1638)) 229 :=
    move_member_to_label I D E (P 1638) 229 0 229 A.inside_1638_0 (by decide)
  have v9 : I.member (P 33) 229 := planes ▸ v8
  have v10 : I.member (P 33) 201 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 229 41 201 136 108 v9 A.signed_136 (by decide)).mp A.inside_33_41
  have v11 : I.member (I.translatePlane 229 (P 1638)) 714 :=
    move_member_to_label I D E (P 1638) 229 488 714 A.inside_1638_488 (by decide)
  have v12 : I.member (P 33) 714 := planes ▸ v11
  have v13 : I.member (P 33) 1416 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 201 714 1416 297 999 v10 A.signed_297 (by decide)).mp v12
  exact A.outside_33_1416 v13

theorem not_479_1574 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 479 ≠ 1574 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 479 2175 479 1574 1229 1101 tested (by decide)
  have v0 : I.member (I.translatePlane 79 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 79 41 0 A.inside_33_41 (by decide)
  have v1 : I.member (I.translatePlane 79 (P 33)) 11 :=
    move_member_to_label I D E (P 33) 79 49 11 A.inside_33_49 (by decide)
  have v2 : I.member (I.translatePlane 79 (P 33)) 243 :=
    move_member_to_label I D E (P 33) 79 284 243 A.inside_33_284 (by decide)
  have v3 : I.member (P 33) 1640 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 1640 479 1574 A.inside_33_652 tested (by decide)).mp A.inside_33_284
  have v4 : I.member (P 33) 1750 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1640 172 1750 749 1102 v3 A.signed_749 (by decide)).mp A.inside_33_172
  have v5 : I.member (I.translatePlane 79 (P 33)) 1712 :=
    move_member_to_label I D E (P 33) 79 1750 1712 v4 (by decide)
  have v6 : I.member (P 196) 1726 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 604 0 1726 479 1574 A.inside_196_604 tested (by decide)).mp A.inside_196_0
  have v7 : I.member (P 196) 1712 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 1726 259 1712 747 742 v6 A.signed_747 (by decide)).mp A.inside_196_259
  have planes : (I.translatePlane 79 (P 33)) = (P 196) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 79 (P 33)) (P 196) 0 11 243 1712 v0 v1 v2 v5 A.inside_196_0 A.inside_196_11 A.inside_196_243 v7 (by decide)
  have v8 : I.member (I.translatePlane 79 (P 33)) 708 :=
    move_member_to_label I D E (P 33) 79 659 708 A.inside_33_659 (by decide)
  have v9 : I.member (P 196) 708 := planes ▸ v8
  have v10 : I.member (P 196) 1696 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 259 708 1696 479 1574 A.inside_196_259 tested (by decide)).mp v9
  have v11 : I.member (P 196) 2072 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 1696 604 2072 1455 1102 v10 A.signed_1455 (by decide)).mp A.inside_196_604
  have v12 : I.member (P 196) 1745 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 2072 1712 1745 360 393 v11 A.signed_360 (by decide)).mp v7
  have v13 : I.member (I.translatePlane 79 (P 33)) 224 :=
    move_member_to_label I D E (P 33) 79 172 224 A.inside_33_172 (by decide)
  have v14 : I.member (P 196) 224 := planes ▸ v13
  have v15 : I.member (P 196) 948 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 259 224 948 362 1095 A.inside_196_259 A.signed_362 (by decide)).mp v14
  have v16 : I.member (P 196) 914 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 1696 948 914 748 765 v10 A.signed_748 (by decide)).mp v15
  have v17 : I.member (P 196) 2113 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 1745 914 2113 1101 1574 v12 sideB (by decide)).mp v16
  exact A.outside_196_2113 v17

theorem not_479_1585 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 479 ≠ 1585 := by
  intro tested
  have v0 : I.member (I.translatePlane 332 (P 33)) 604 :=
    move_member_to_label I D E (P 33) 332 284 604 A.inside_33_284 (by decide)
  have v1 : I.member (I.translatePlane 332 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 332 652 0 A.inside_33_652 (by decide)
  have v2 : I.member (P 33) 1633 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 1633 479 1585 A.inside_33_652 tested (by decide)).mp A.inside_33_284
  have v3 : I.member (I.translatePlane 332 (P 33)) 1710 :=
    move_member_to_label I D E (P 33) 332 1633 1710 v2 (by decide)
  have v4 : I.member (P 33) 1629 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1633 172 1629 735 734 v2 A.signed_735 (by decide)).mp A.inside_33_172
  have v5 : I.member (P 33) 1953 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1629 659 1953 1217 1055 v4 A.signed_1217 (by decide)).mp A.inside_33_659
  have v6 : I.member (I.translatePlane 332 (P 33)) 1556 :=
    move_member_to_label I D E (P 33) 332 1953 1556 v5 (by decide)
  have v7 : I.member (P 196) 1710 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 604 0 1710 479 1585 A.inside_196_604 tested (by decide)).mp A.inside_196_0
  have v8 : I.member (P 196) 1548 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 1710 11 1548 1217 1055 v7 A.signed_1217 (by decide)).mp A.inside_196_11
  have v9 : I.member (P 196) 1556 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 1548 96 1556 735 734 v8 A.signed_735 (by decide)).mp A.inside_196_96
  have planes : (I.translatePlane 332 (P 33)) = (P 196) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 332 (P 33)) (P 196) 604 0 1710 1556 v0 v1 v3 v6 A.inside_196_604 A.inside_196_0 v7 v9 (by decide)
  have v10 : I.member (I.translatePlane 332 (P 33)) 332 :=
    move_member_to_label I D E (P 33) 332 0 332 A.inside_33_0 (by decide)
  have v11 : I.member (P 196) 332 := planes ▸ v10
  exact A.outside_196_332 v11

theorem not_479_2157 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 479 ≠ 2157 := by
  intro tested
  have v0 : I.member (I.translatePlane 332 (P 33)) 604 :=
    move_member_to_label I D E (P 33) 332 284 604 A.inside_33_284 (by decide)
  have v1 : I.member (I.translatePlane 332 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 332 652 0 A.inside_33_652 (by decide)
  have v2 : I.member (P 33) 1953 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 1953 479 2157 A.inside_33_652 tested (by decide)).mp A.inside_33_284
  have v3 : I.member (I.translatePlane 332 (P 33)) 1556 :=
    move_member_to_label I D E (P 33) 332 1953 1556 v2 (by decide)
  have v4 : I.member (P 33) 1629 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1953 659 1629 893 1055 v2 A.signed_893 (by decide)).mp A.inside_33_659
  have v5 : I.member (P 33) 1633 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1629 172 1633 730 734 v4 A.signed_730 (by decide)).mp A.inside_33_172
  have v6 : I.member (I.translatePlane 332 (P 33)) 1710 :=
    move_member_to_label I D E (P 33) 332 1633 1710 v5 (by decide)
  have v7 : I.member (P 196) 1556 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 604 0 1556 479 2157 A.inside_196_604 tested (by decide)).mp A.inside_196_0
  have v8 : I.member (P 196) 1548 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 1556 96 1548 730 734 v7 A.signed_730 (by decide)).mp A.inside_196_96
  have v9 : I.member (P 196) 1710 :=
    (NativeBinary.line_membership_iff I D C E (P 196) 1548 11 1710 893 1055 v8 A.signed_893 (by decide)).mp A.inside_196_11
  have planes : (I.translatePlane 332 (P 33)) = (P 196) :=
    equal_planes_of_two_distinct_sums I D E (I.translatePlane 332 (P 33)) (P 196) 604 0 1556 1710 v0 v1 v3 v6 A.inside_196_604 A.inside_196_0 v7 v9 (by decide)
  have v10 : I.member (I.translatePlane 332 (P 33)) 332 :=
    move_member_to_label I D E (P 33) 332 0 332 A.inside_33_0 (by decide)
  have v11 : I.member (P 196) 332 := planes ▸ v10
  exact A.outside_196_332 v11

end PlaneTranslateCertificate.JunctionFamily.TranslatedInitial

#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_258_1596
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_258_1954
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_332_1134
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_332_1697
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_332_2025
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_343_1150
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_369_1635
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_369_2074
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_479_1870
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_38_702
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_39_339
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_40_587
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_41_1921
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_49_320
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_49_583
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_49_653
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_49_1033
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_49_1194
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_49_1415
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_90_660
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_116_352
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_123_626
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_129_445
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_248_220
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_258_1339
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_280_199
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_313_107
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_332_908
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_332_1343
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_343_1012
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_343_1406
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_465_905
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_465_913
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_479_1316
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_479_1574
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_479_1585
#print axioms PlaneTranslateCertificate.JunctionFamily.TranslatedInitial.not_479_2157
