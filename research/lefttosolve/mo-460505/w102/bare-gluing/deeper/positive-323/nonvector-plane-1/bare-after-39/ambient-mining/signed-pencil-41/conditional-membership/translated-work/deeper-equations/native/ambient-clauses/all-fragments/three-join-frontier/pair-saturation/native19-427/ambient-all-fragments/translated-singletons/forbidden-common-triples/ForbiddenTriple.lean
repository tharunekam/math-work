import NativeJunctionOrbit
import CommonSignedPlane

namespace PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

structure Original {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (P : Nat → Plane) : Prop where
  inside_33_652 : I.member (P 33) 652
  inside_33_172 : I.member (P 33) 172
  inside_33_284 : I.member (P 33) 284
  inside_33_0 : I.member (P 33) 0
  inside_33_49 : I.member (P 33) 49
  inside_737_36 : I.member (P 737) 36
  inside_737_0 : I.member (P 737) 0
  inside_737_243 : I.member (P 737) 243
  inside_737_91 : I.member (P 737) 91
  inside_11_135 : I.member (P 11) 135
  inside_11_27 : I.member (P 11) 27
  outside_11_572 : ¬ I.member (P 11) 572
  inside_737_11 : I.member (P 737) 11
  outside_33_305 : ¬ I.member (P 33) 305
  inside_775_361 : I.member (P 775) 361
  inside_775_45 : I.member (P 775) 45
  inside_775_16 : I.member (P 775) 16
  inside_775_263 : I.member (P 775) 263
  inside_33_659 : I.member (P 33) 659
  inside_33_41 : I.member (P 33) 41
  inside_13_379 : I.member (P 13) 379
  inside_13_63 : I.member (P 13) 63
  outside_13_284 : ¬ I.member (P 13) 284
  outside_775_399 : ¬ I.member (P 775) 399
  inside_8_361 : I.member (P 8) 361
  inside_8_29 : I.member (P 8) 29
  inside_8_16 : I.member (P 8) 16
  inside_8_388 : I.member (P 8) 388
  inside_159_337 : I.member (P 159) 337
  inside_159_5 : I.member (P 159) 5
  outside_159_726 : ¬ I.member (P 159) 726
  inside_8_0 : I.member (P 8) 0
  outside_33_23 : ¬ I.member (P 33) 23
  inside_2248_0 : I.member (P 2248) 0
  inside_2248_1423 : I.member (P 2248) 1423
  inside_2248_737 : I.member (P 2248) 737
  inside_2248_788 : I.member (P 2248) 788
  inside_16_774 : I.member (P 16) 774
  inside_16_0 : I.member (P 16) 0
  outside_16_788 : ¬ I.member (P 16) 788
  outside_2248_1426 : ¬ I.member (P 2248) 1426
  inside_1000_0 : I.member (P 1000) 0
  inside_1000_131 : I.member (P 1000) 131
  inside_1000_82 : I.member (P 1000) 82
  inside_1000_1600 : I.member (P 1000) 1600
  inside_1000_10 : I.member (P 1000) 10
  outside_1000_120 : ¬ I.member (P 1000) 120
  inside_250_568 : I.member (P 250) 568
  inside_250_29 : I.member (P 250) 29
  inside_250_122 : I.member (P 250) 122
  inside_250_363 : I.member (P 250) 363
  inside_202_274 : I.member (P 202) 274
  inside_202_84 : I.member (P 202) 84
  outside_202_601 : ¬ I.member (P 202) 601
  outside_250_383 : ¬ I.member (P 250) 383
  inside_39_162 : I.member (P 39) 162
  inside_39_48 : I.member (P 39) 48
  inside_39_0 : I.member (P 39) 0
  inside_39_41 : I.member (P 39) 41
  inside_429_443 : I.member (P 429) 443
  inside_429_33 : I.member (P 429) 33
  outside_429_65 : ¬ I.member (P 429) 65
  outside_39_49 : ¬ I.member (P 39) 49
  inside_1170_167 : I.member (P 1170) 167
  inside_1170_406 : I.member (P 1170) 406
  inside_1170_33 : I.member (P 1170) 33
  inside_1170_360 : I.member (P 1170) 360
  inside_191_115 : I.member (P 191) 115
  inside_191_0 : I.member (P 191) 0
  outside_191_218 : ¬ I.member (P 191) 218
  outside_33_354 : ¬ I.member (P 33) 354
  inside_76_0 : I.member (P 76) 0
  inside_76_1436 : I.member (P 76) 1436
  inside_76_1455 : I.member (P 76) 1455
  inside_76_249 : I.member (P 76) 249
  inside_76_2183 : I.member (P 76) 2183
  inside_639_1436 : I.member (P 639) 1436
  inside_639_0 : I.member (P 639) 0
  outside_639_493 : ¬ I.member (P 639) 493
  outside_76_1291 : ¬ I.member (P 76) 1291
  inside_149_347 : I.member (P 149) 347
  inside_149_82 : I.member (P 149) 82
  inside_149_0 : I.member (P 149) 0
  inside_149_1834 : I.member (P 149) 1834
  inside_149_65 : I.member (P 149) 65
  inside_1986_659 : I.member (P 1986) 659
  inside_1986_0 : I.member (P 1986) 0
  outside_1986_751 : ¬ I.member (P 1986) 751
  outside_149_116 : ¬ I.member (P 149) 116
  inside_1303_1784 : I.member (P 1303) 1784
  inside_1303_568 : I.member (P 1303) 568
  inside_1303_0 : I.member (P 1303) 0
  inside_1303_122 : I.member (P 1303) 122
  inside_1303_49 : I.member (P 1303) 49
  inside_106_1857 : I.member (P 106) 1857
  inside_106_1142 : I.member (P 106) 1142
  outside_106_1179 : ¬ I.member (P 106) 1179
  outside_1303_41 : ¬ I.member (P 1303) 41
  inside_483_1033 : I.member (P 483) 1033
  inside_483_0 : I.member (P 483) 0
  inside_483_578 : I.member (P 483) 578
  inside_483_372 : I.member (P 483) 372
  inside_483_783 : I.member (P 483) 783
  inside_410_112 : I.member (P 410) 112
  inside_410_0 : I.member (P 410) 0
  outside_410_478 : ¬ I.member (P 410) 478
  outside_483_1520 : ¬ I.member (P 483) 1520
  inside_55_1740 : I.member (P 55) 1740
  inside_55_0 : I.member (P 55) 0
  inside_55_1499 : I.member (P 55) 1499
  inside_55_243 : I.member (P 55) 243
  inside_37_122 : I.member (P 37) 122
  inside_37_10 : I.member (P 37) 10
  outside_37_1034 : ¬ I.member (P 37) 1034
  inside_55_40 : I.member (P 55) 40
  outside_33_893 : ¬ I.member (P 33) 893
  inside_71_1084 : I.member (P 71) 1084
  inside_71_4 : I.member (P 71) 4
  inside_71_357 : I.member (P 71) 357
  inside_71_730 : I.member (P 71) 730
  outside_71_458 : ¬ I.member (P 71) 458
  signed_407 : D 407 = 687
  signed_282 : D 282 = 472
  signed_15 : D 15 = 255
  signed_337 : D 337 = 392
  signed_1417 : D 1417 = 1856
  signed_1445 : D 1445 = 1788
  signed_336 : D 336 = 393
  signed_29 : D 29 = 392
  signed_245 : D 245 = 607
  signed_46 : D 46 = 1788
  signed_11 : D 11 = 254
  signed_1416 : D 1416 = 1842
  signed_931 : D 931 = 2098
  signed_99 : D 99 = 92
  signed_338 : D 338 = 472
  signed_33 : D 33 = 393
  signed_16 : D 16 = 377
  signed_89 : D 89 = 112
  signed_34 : D 34 = 32
  signed_261 : D 261 = 255
  signed_283 : D 283 = 687
  signed_361 : D 361 = 377
  signed_244 : D 244 = 972
  signed_749 : D 749 = 1102
  signed_731 : D 731 = 972
  signed_730 : D 730 = 734
  signed_1216 : D 1216 = 972
  signed_250 : D 250 = 2098
  signed_299 : D 299 = 281
  signed_930 : D 930 = 1621
  signed_4 : D 4 = 734
  signed_1425 : D 1425 = 1842
  signed_1133 : D 1133 = 349
  signed_297 : D 297 = 999
  signed_1217 : D 1217 = 1055
  signed_1456 : D 1456 = 650
  signed_807 : D 807 = 2108
  signed_81 : D 81 = 810
  signed_364 : D 364 = 2108
  signed_1131 : D 1131 = 650
  signed_1455 : D 1455 = 1102
  signed_747 : D 747 = 742

theorem not_36_294 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 36 ≠ 294 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 36 258 36 294 303 258 tested (by decide)
  have v0 : I.member (P 33) 688 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 688 258 294 A.inside_33_652 sideB (by decide)).mp A.inside_33_172
  have v1 : I.member (P 33) 564 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 688 284 564 407 687 v0 A.signed_407 (by decide)).mp A.inside_33_284
  have v2 : I.member (P 33) 673 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 564 0 673 282 472 v1 A.signed_282 (by decide)).mp A.inside_33_0
  have v3 : I.member (P 33) 184 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 673 652 184 15 255 v2 A.signed_15 (by decide)).mp A.inside_33_652
  have v4 : I.member (P 737) 258 :=
    (NativeBinary.line_membership_iff I D C E (P 737) 36 0 258 36 294 A.inside_737_36 tested (by decide)).mp A.inside_737_0
  have v5 : I.member (P 737) 492 :=
    (NativeBinary.line_membership_iff I D C E (P 737) 258 243 492 15 255 v4 A.signed_15 (by decide)).mp A.inside_737_243
  have v6 : I.member (P 737) 682 :=
    (NativeBinary.line_membership_iff I D C E (P 737) 492 36 682 282 472 v5 A.signed_282 (by decide)).mp A.inside_737_36
  have v7 : I.member (I.translatePlane 321 (P 737)) 184 :=
    move_member_to_label I D E (P 737) 321 682 184 v6 (by decide)
  have v8 : I.member (P 737) 547 :=
    (NativeBinary.line_membership_iff I D C E (P 737) 492 91 547 337 392 v5 A.signed_337 (by decide)).mp A.inside_737_91
  have v9 : I.member (I.translatePlane 321 (P 737)) 49 :=
    move_member_to_label I D E (P 737) 321 547 49 v8 (by decide)
  have v10 : I.member (I.translatePlane 321 (P 737)) 564 :=
    move_member_to_label I D E (P 737) 321 243 564 A.inside_737_243 (by decide)
  have v11 : D 108 ≠ 653 :=
    excluded_signed_third I D C (P 11) 135 27 572 108 653 (by decide) A.inside_11_135 A.inside_11_27 A.outside_11_572 (by decide) (by decide)
  have independent : ¬ I.collinear 184 49 564 := by
    intro commonLine
    have needed := (E.sums 184 49 564 commonLine).1
    rw [show pairAxis 184 49 = 108 by decide,
      show tripleSum 184 49 564 = 653 by decide] at needed
    exact v11 needed
  have planes : (I.translatePlane 321 (P 737)) = (P 33) :=
    I.uniquePlane (I.translatePlane 321 (P 737)) (P 33) 184 49 564 v7 v9 v10 v3 A.inside_33_49 v1 independent
  have v12 : I.member (I.translatePlane 321 (P 737)) 305 :=
    move_member_to_label I D E (P 737) 321 11 305 A.inside_737_11 (by decide)
  have v13 : I.member (P 33) 305 :=
    planes ▸ v12
  exact A.outside_33_305 v13

theorem not_41_2039 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 41 ≠ 2039 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 41 2079 41 2039 1202 1161 tested (by decide)
  have v0 : I.member (P 775) 2095 :=
    (NativeBinary.line_membership_iff I D C E (P 775) 45 16 2095 41 2039 A.inside_775_45 tested (by decide)).mp A.inside_775_16
  have v1 : I.member (P 775) 266 :=
    (NativeBinary.line_membership_iff I D C E (P 775) 2095 263 266 1417 1856 v0 A.signed_1417 (by decide)).mp A.inside_775_263
  have v2 : I.member (I.translatePlane 361 (P 33)) 361 :=
    move_member_to_label I D E (P 33) 361 0 361 A.inside_33_0 (by decide)
  have v3 : I.member (I.translatePlane 361 (P 33)) 45 :=
    move_member_to_label I D E (P 33) 361 659 45 A.inside_33_659 (by decide)
  have v4 : I.member (P 33) 2079 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 0 2079 41 2039 A.inside_33_41 tested (by decide)).mp A.inside_33_0
  have v5 : I.member (P 33) 265 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 2079 284 265 1445 1788 v4 A.signed_1445 (by decide)).mp A.inside_33_284
  have v6 : I.member (P 33) 229 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 265 172 229 336 393 v5 A.signed_336 (by decide)).mp A.inside_33_172
  have v7 : I.member (I.translatePlane 361 (P 33)) 266 :=
    move_member_to_label I D E (P 33) 361 229 266 v6 (by decide)
  have v8 : D 343 ≠ 642 :=
    excluded_signed_third I D C (P 13) 379 63 284 343 642 (by decide) A.inside_13_379 A.inside_13_63 A.outside_13_284 (by decide) (by decide)
  have independent : ¬ I.collinear 361 45 266 := by
    intro commonLine
    have needed := (E.sums 361 45 266 commonLine).1
    rw [show pairAxis 361 45 = 343 by decide,
      show tripleSum 361 45 266 = 642 by decide] at needed
    exact v8 needed
  have planes : (I.translatePlane 361 (P 33)) = (P 775) :=
    I.uniquePlane (I.translatePlane 361 (P 33)) (P 775) 361 45 266 v2 v3 v7 A.inside_775_361 A.inside_775_45 v1 independent
  have v9 : I.member (I.translatePlane 361 (P 33)) 399 :=
    move_member_to_label I D E (P 33) 361 41 399 A.inside_33_41 (by decide)
  have v10 : I.member (P 775) 399 :=
    planes ▸ v9
  exact A.outside_775_399 v10

theorem not_49_591 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 49 ≠ 591 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 49 626 49 591 479 439 tested (by decide)
  have v0 : I.member (P 33) 711 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 711 479 591 A.inside_33_652 sideA (by decide)).mp A.inside_33_284
  have v1 : I.member (P 33) 21 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 711 659 21 29 392 v0 A.signed_29 (by decide)).mp A.inside_33_659
  have v2 : I.member (P 33) 261 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 21 0 261 15 255 v1 A.signed_15 (by decide)).mp A.inside_33_0
  have v3 : I.member (P 33) 626 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 626 49 591 A.inside_33_49 tested (by decide)).mp A.inside_33_0
  have v4 : I.member (I.translatePlane 227 (P 8)) 261 :=
    move_member_to_label I D E (P 8) 227 361 261 A.inside_8_361 (by decide)
  have v5 : I.member (I.translatePlane 227 (P 8)) 172 :=
    move_member_to_label I D E (P 8) 227 29 172 A.inside_8_29 (by decide)
  have v6 : I.member (P 8) 630 :=
    (NativeBinary.line_membership_iff I D C E (P 8) 29 16 630 49 591 A.inside_8_29 tested (by decide)).mp A.inside_8_16
  have v7 : I.member (P 8) 669 :=
    (NativeBinary.line_membership_iff I D C E (P 8) 630 388 669 245 607 v6 A.signed_245 (by decide)).mp A.inside_8_388
  have v8 : I.member (I.translatePlane 227 (P 8)) 626 :=
    move_member_to_label I D E (P 8) 227 669 626 v7 (by decide)
  have v9 : D 335 ≠ 57 :=
    excluded_signed_third I D C (P 159) 337 5 726 335 57 (by decide) A.inside_159_337 A.inside_159_5 A.outside_159_726 (by decide) (by decide)
  have independent : ¬ I.collinear 261 172 626 := by
    intro commonLine
    have needed := (E.sums 261 172 626 commonLine).1
    rw [show pairAxis 261 172 = 335 by decide,
      show tripleSum 261 172 626 = 57 by decide] at needed
    exact v9 needed
  have planes : (I.translatePlane 227 (P 8)) = (P 33) :=
    I.uniquePlane (I.translatePlane 227 (P 8)) (P 33) 261 172 626 v4 v5 v8 v2 A.inside_33_172 v3 independent
  have v10 : I.member (I.translatePlane 227 (P 8)) 227 :=
    move_member_to_label I D E (P 8) 227 0 227 A.inside_8_0 (by decide)
  have v11 : I.member (P 33) 227 :=
    planes ▸ v10
  have v12 : I.member (P 33) 23 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 227 711 23 245 607 v11 A.signed_245 (by decide)).mp v0
  exact A.outside_33_23 v12

theorem not_49_717 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 49 ≠ 717 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 49 698 49 717 326 394 tested (by decide)
  have v0 : I.member (P 2248) 774 :=
    (NativeBinary.line_membership_iff I D C E (P 2248) 1423 737 774 394 717 A.inside_2248_1423 sideB (by decide)).mp A.inside_2248_737
  have v1 : I.member (P 33) 698 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 698 49 717 A.inside_33_49 tested (by decide)).mp A.inside_33_0
  have v2 : I.member (P 33) 1521 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 698 652 1521 46 1788 v1 A.signed_46 (by decide)).mp A.inside_33_652
  have v3 : I.member (I.translatePlane 774 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 774 1521 0 v2 (by decide)
  have v4 : I.member (I.translatePlane 774 (P 33)) 774 :=
    move_member_to_label I D E (P 33) 774 0 774 A.inside_33_0 (by decide)
  have v5 : I.member (I.translatePlane 774 (P 33)) 788 :=
    move_member_to_label I D E (P 33) 774 41 788 A.inside_33_41 (by decide)
  have v6 : D 774 ≠ 1481 :=
    excluded_signed_third I D C (P 16) 774 0 788 774 1481 (by decide) A.inside_16_774 A.inside_16_0 A.outside_16_788 (by decide) (by decide)
  have independent : ¬ I.collinear 0 774 788 := by
    intro commonLine
    have needed := (E.sums 0 774 788 commonLine).1
    rw [show pairAxis 0 774 = 774 by decide,
      show tripleSum 0 774 788 = 1481 by decide] at needed
    exact v6 needed
  have planes : (I.translatePlane 774 (P 33)) = (P 2248) :=
    I.uniquePlane (I.translatePlane 774 (P 33)) (P 2248) 0 774 788 v3 v4 v5 A.inside_2248_0 v0 A.inside_2248_788 independent
  have v7 : I.member (I.translatePlane 774 (P 33)) 1426 :=
    move_member_to_label I D E (P 33) 774 652 1426 A.inside_33_652 (by decide)
  have v8 : I.member (P 2248) 1426 :=
    planes ▸ v7
  exact A.outside_2248_1426 v8

theorem not_of_prior_49_1458 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) (prior : D 258 ≠ 2098) : D 49 ≠ 1458 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 49 1529 49 1458 800 778 tested (by decide)
  have v0 : I.member (P 1000) 1608 :=
    (NativeBinary.line_membership_iff I D C E (P 1000) 131 82 1608 49 1458 A.inside_1000_131 tested (by decide)).mp A.inside_1000_82
  have v1 : I.member (P 1000) 1843 :=
    (NativeBinary.line_membership_iff I D C E (P 1000) 1608 1600 1843 11 254 v0 A.signed_11 (by decide)).mp A.inside_1000_1600
  have v2 : I.member (P 1000) 19 :=
    (NativeBinary.line_membership_iff I D C E (P 1000) 1843 10 19 1416 1842 v1 A.signed_1416 (by decide)).mp A.inside_1000_10
  have v3 : I.member (P 1000) 507 :=
    (NativeBinary.line_membership_iff I D C E (P 1000) 19 1608 507 931 2098 v2 A.signed_931 (by decide)).mp v0
  have v4 : I.member (I.translatePlane 101 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 101 172 0 A.inside_33_172 (by decide)
  have v5 : I.member (I.translatePlane 101 (P 33)) 507 :=
    move_member_to_label I D E (P 33) 101 652 507 A.inside_33_652 (by decide)
  have v6 : I.member (P 33) 1529 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 1529 49 1458 A.inside_33_49 tested (by decide)).mp A.inside_33_0
  have v7 : I.member (I.translatePlane 101 (P 33)) 1600 :=
    move_member_to_label I D E (P 33) 101 1529 1600 v6 (by decide)
  have independent : ¬ I.collinear 0 507 1600 := by
    intro commonLine
    have needed := (E.sums 0 507 1600 commonLine).1
    rw [show pairAxis 0 507 = 258 by decide,
      show tripleSum 0 507 1600 = 2098 by decide] at needed
    exact prior needed
  have planes : (I.translatePlane 101 (P 33)) = (P 1000) :=
    I.uniquePlane (I.translatePlane 101 (P 33)) (P 1000) 0 507 1600 v4 v5 v7 A.inside_1000_0 v3 A.inside_1000_1600 independent
  have v8 : I.member (I.translatePlane 101 (P 33)) 120 :=
    move_member_to_label I D E (P 33) 101 49 120 A.inside_33_49 (by decide)
  have v9 : I.member (P 1000) 120 :=
    planes ▸ v8
  exact A.outside_1000_120 v9

theorem not_93_259 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 93 ≠ 259 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 93 409 93 259 343 409 tested (by decide)
  have v0 : I.member (P 250) 435 :=
    (NativeBinary.line_membership_iff I D C E (P 250) 122 29 435 93 259 A.inside_250_122 tested (by decide)).mp A.inside_250_29
  have v1 : I.member (P 250) 356 :=
    (NativeBinary.line_membership_iff I D C E (P 250) 435 363 356 99 92 v0 A.signed_99 (by decide)).mp A.inside_250_363
  have v2 : I.member (P 33) 575 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 575 343 259 A.inside_33_659 sideA (by decide)).mp A.inside_33_0
  have v3 : I.member (P 33) 709 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 575 172 709 338 472 v2 A.signed_338 (by decide)).mp A.inside_33_172
  have v4 : I.member (P 33) 16 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 709 652 16 33 393 v3 A.signed_33 (by decide)).mp A.inside_33_652
  have v5 : I.member (P 33) 361 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 0 361 16 377 v4 A.signed_16 (by decide)).mp A.inside_33_0
  have v6 : I.member (P 33) 307 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 361 284 307 89 112 v5 A.signed_89 (by decide)).mp A.inside_33_284
  have v7 : I.member (I.translatePlane 369 (P 33)) 568 :=
    move_member_to_label I D E (P 33) 369 307 568 v6 (by decide)
  have v8 : I.member (I.translatePlane 369 (P 33)) 29 :=
    move_member_to_label I D E (P 33) 369 659 29 A.inside_33_659 (by decide)
  have v9 : I.member (P 33) 14 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 16 41 14 34 32 v4 A.signed_34 (by decide)).mp A.inside_33_41
  have v10 : I.member (I.translatePlane 369 (P 33)) 356 :=
    move_member_to_label I D E (P 33) 369 14 356 v9 (by decide)
  have v11 : D 433 ≠ 221 :=
    excluded_signed_third I D C (P 202) 274 84 601 433 221 (by decide) A.inside_202_274 A.inside_202_84 A.outside_202_601 (by decide) (by decide)
  have independent : ¬ I.collinear 568 29 356 := by
    intro commonLine
    have needed := (E.sums 568 29 356 commonLine).1
    rw [show pairAxis 568 29 = 433 by decide,
      show tripleSum 568 29 356 = 221 by decide] at needed
    exact v11 needed
  have planes : (I.translatePlane 369 (P 33)) = (P 250) :=
    I.uniquePlane (I.translatePlane 369 (P 33)) (P 250) 568 29 356 v7 v8 v10 A.inside_250_568 A.inside_250_29 v1 independent
  have v12 : I.member (I.translatePlane 369 (P 33)) 383 :=
    move_member_to_label I D E (P 33) 369 41 383 A.inside_33_41 (by decide)
  have v13 : I.member (P 250) 383 :=
    planes ▸ v12
  exact A.outside_250_383 v13

theorem not_129_359 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 129 ≠ 359 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 129 257 129 359 479 257 tested (by decide)
  have v0 : I.member (P 39) 419 :=
    (NativeBinary.line_membership_iff I D C E (P 39) 162 48 419 129 359 A.inside_39_162 tested (by decide)).mp A.inside_39_48
  have v1 : I.member (P 33) 425 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 425 479 359 A.inside_33_652 sideA (by decide)).mp A.inside_33_284
  have v2 : I.member (P 33) 419 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 425 659 419 261 255 v1 A.signed_261 (by decide)).mp A.inside_33_659
  have v3 : I.member (I.translatePlane 0 (P 33)) 419 :=
    move_member_to_label I D E (P 33) 0 419 419 v2 (by decide)
  have v4 : I.member (I.translatePlane 0 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 0 0 0 A.inside_33_0 (by decide)
  have v5 : I.member (I.translatePlane 0 (P 33)) 41 :=
    move_member_to_label I D E (P 33) 0 41 41 A.inside_33_41 (by decide)
  have v6 : D 419 ≠ 457 :=
    excluded_signed_third I D C (P 429) 443 33 65 419 457 (by decide) A.inside_429_443 A.inside_429_33 A.outside_429_65 (by decide) (by decide)
  have independent : ¬ I.collinear 419 0 41 := by
    intro commonLine
    have needed := (E.sums 419 0 41 commonLine).1
    rw [show pairAxis 419 0 = 419 by decide,
      show tripleSum 419 0 41 = 457 by decide] at needed
    exact v6 needed
  have planes : (I.translatePlane 0 (P 33)) = (P 39) :=
    I.uniquePlane (I.translatePlane 0 (P 33)) (P 39) 419 0 41 v3 v4 v5 v0 A.inside_39_0 A.inside_39_41 independent
  have v7 : I.member (I.translatePlane 0 (P 33)) 49 :=
    move_member_to_label I D E (P 33) 0 49 49 A.inside_33_49 (by decide)
  have v8 : I.member (P 39) 49 :=
    planes ▸ v7
  exact A.outside_39_49 v8

theorem not_147_563 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 147 ≠ 563 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 147 659 147 563 463 343 tested (by decide)
  have v0 : I.member (P 33) 147 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 147 343 563 A.inside_33_659 sideB (by decide)).mp A.inside_33_0
  have v1 : I.member (I.translatePlane 17 (P 1170)) 172 :=
    move_member_to_label I D E (P 1170) 17 167 172 A.inside_1170_167 (by decide)
  have v2 : I.member (P 1170) 376 :=
    (NativeBinary.line_membership_iff I D C E (P 1170) 406 33 376 463 563 A.inside_1170_406 sideA (by decide)).mp A.inside_1170_33
  have v3 : I.member (P 1170) 721 :=
    (NativeBinary.line_membership_iff I D C E (P 1170) 376 360 721 16 377 v2 A.signed_16 (by decide)).mp A.inside_1170_360
  have v4 : I.member (P 1170) 153 :=
    (NativeBinary.line_membership_iff I D C E (P 1170) 721 167 153 283 687 v3 A.signed_283 (by decide)).mp A.inside_1170_167
  have v5 : I.member (P 1170) 142 :=
    (NativeBinary.line_membership_iff I D C E (P 1170) 153 406 142 361 377 v4 A.signed_361 (by decide)).mp A.inside_1170_406
  have v6 : I.member (I.translatePlane 17 (P 1170)) 147 :=
    move_member_to_label I D E (P 1170) 17 142 147 v5 (by decide)
  have v7 : I.member (I.translatePlane 17 (P 1170)) 41 :=
    move_member_to_label I D E (P 1170) 17 33 41 A.inside_1170_33 (by decide)
  have v8 : D 115 ≠ 6 :=
    excluded_signed_third I D C (P 191) 115 0 218 115 6 (by decide) A.inside_191_115 A.inside_191_0 A.outside_191_218 (by decide) (by decide)
  have independent : ¬ I.collinear 172 147 41 := by
    intro commonLine
    have needed := (E.sums 172 147 41 commonLine).1
    rw [show pairAxis 172 147 = 115 by decide,
      show tripleSum 172 147 41 = 6 by decide] at needed
    exact v8 needed
  have planes : (I.translatePlane 17 (P 1170)) = (P 33) :=
    I.uniquePlane (I.translatePlane 17 (P 1170)) (P 33) 172 147 41 v1 v6 v7 A.inside_33_172 v0 A.inside_33_41 independent
  have v9 : I.member (I.translatePlane 17 (P 1170)) 354 :=
    move_member_to_label I D E (P 1170) 17 376 354 v2 (by decide)
  have v10 : I.member (P 33) 354 :=
    planes ▸ v9
  exact A.outside_33_354 v10

theorem not_258_1590 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 258 ≠ 1590 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 258 2061 258 1590 1437 1206 tested (by decide)
  have v0 : I.member (P 76) 948 :=
    (NativeBinary.line_membership_iff I D C E (P 76) 1455 249 948 1206 1590 A.inside_76_1455 sideB (by decide)).mp A.inside_76_249
  have v1 : I.member (P 76) 2164 :=
    (NativeBinary.line_membership_iff I D C E (P 76) 948 1436 2164 244 972 v0 A.signed_244 (by decide)).mp A.inside_76_1436
  have v2 : I.member (P 76) 1697 :=
    (NativeBinary.line_membership_iff I D C E (P 76) 2164 2183 1697 11 254 v1 A.signed_11 (by decide)).mp A.inside_76_2183
  have v3 : I.member (P 76) 980 :=
    (NativeBinary.line_membership_iff I D C E (P 76) 1697 948 980 749 1102 v2 A.signed_749 (by decide)).mp v0
  have v4 : I.member (P 76) 493 :=
    (NativeBinary.line_membership_iff I D C E (P 76) 980 249 493 731 972 v3 A.signed_731 (by decide)).mp A.inside_76_249
  have v5 : I.member (P 33) 1741 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 1741 258 1590 A.inside_33_652 tested (by decide)).mp A.inside_33_172
  have v6 : I.member (P 33) 1745 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1741 284 1745 730 734 v5 A.signed_730 (by decide)).mp A.inside_33_284
  have v7 : I.member (I.translatePlane 1291 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 1291 1745 0 v6 (by decide)
  have v8 : I.member (I.translatePlane 1291 (P 33)) 1436 :=
    move_member_to_label I D E (P 33) 1291 172 1436 A.inside_33_172 (by decide)
  have v9 : I.member (P 33) 1497 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1741 41 1497 1216 972 v5 A.signed_1216 (by decide)).mp A.inside_33_41
  have v10 : I.member (I.translatePlane 1291 (P 33)) 493 :=
    move_member_to_label I D E (P 33) 1291 1497 493 v9 (by decide)
  have v11 : D 1436 ≠ 1188 :=
    excluded_signed_third I D C (P 639) 1436 0 493 1436 1188 (by decide) A.inside_639_1436 A.inside_639_0 A.outside_639_493 (by decide) (by decide)
  have independent : ¬ I.collinear 0 1436 493 := by
    intro commonLine
    have needed := (E.sums 0 1436 493 commonLine).1
    rw [show pairAxis 0 1436 = 1436 by decide,
      show tripleSum 0 1436 493 = 1188 by decide] at needed
    exact v11 needed
  have planes : (I.translatePlane 1291 (P 33)) = (P 76) :=
    I.uniquePlane (I.translatePlane 1291 (P 33)) (P 76) 0 1436 493 v7 v8 v10 A.inside_76_0 A.inside_76_1436 v4 independent
  have v12 : I.member (I.translatePlane 1291 (P 33)) 1291 :=
    move_member_to_label I D E (P 33) 1291 0 1291 A.inside_33_0 (by decide)
  have v13 : I.member (P 76) 1291 :=
    planes ▸ v12
  exact A.outside_76_1291 v13

theorem not_265_188 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 265 ≠ 188 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 265 652 265 188 414 332 tested (by decide)
  have v0 : I.member (P 149) 491 :=
    (NativeBinary.line_membership_iff I D C E (P 149) 347 82 491 265 188 A.inside_149_347 tested (by decide)).mp A.inside_149_82
  have v1 : I.member (P 149) 1619 :=
    (NativeBinary.line_membership_iff I D C E (P 149) 491 0 1619 250 2098 v0 A.signed_250 (by decide)).mp A.inside_149_0
  have v2 : I.member (P 149) 1574 :=
    (NativeBinary.line_membership_iff I D C E (P 149) 1619 1834 1574 299 281 v1 A.signed_299 (by decide)).mp A.inside_149_1834
  have v3 : I.member (P 149) 102 :=
    (NativeBinary.line_membership_iff I D C E (P 149) 1574 65 102 930 1621 v2 A.signed_930 (by decide)).mp A.inside_149_65
  have v4 : I.member (P 149) 440 :=
    (NativeBinary.line_membership_iff I D C E (P 149) 102 347 440 245 607 v3 A.signed_245 (by decide)).mp A.inside_149_347
  have v5 : I.member (P 149) 436 :=
    (NativeBinary.line_membership_iff I D C E (P 149) 102 82 436 16 377 v3 A.signed_16 (by decide)).mp A.inside_149_82
  have v6 : I.member (P 149) 1166 :=
    (NativeBinary.line_membership_iff I D C E (P 149) 440 436 1166 4 734 v4 A.signed_4 (by decide)).mp v5
  have v7 : I.member (P 149) 1610 :=
    (NativeBinary.line_membership_iff I D C E (P 149) 1166 1619 1610 1425 1842 v6 A.signed_1425 (by decide)).mp v1
  have v8 : I.member (P 149) 826 :=
    (NativeBinary.line_membership_iff I D C E (P 149) 1610 436 826 1133 349 v7 A.signed_1133 (by decide)).mp v5
  have v9 : I.member (I.translatePlane 102 (P 33)) 102 :=
    move_member_to_label I D E (P 33) 102 0 102 A.inside_33_0 (by decide)
  have v10 : I.member (I.translatePlane 102 (P 33)) 491 :=
    move_member_to_label I D E (P 33) 102 659 491 A.inside_33_659 (by decide)
  have v11 : I.member (P 33) 265 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 0 265 332 188 A.inside_33_652 sideB (by decide)).mp A.inside_33_0
  have v12 : I.member (P 33) 751 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 265 49 751 297 999 v11 A.signed_297 (by decide)).mp A.inside_33_49
  have v13 : I.member (I.translatePlane 102 (P 33)) 826 :=
    move_member_to_label I D E (P 33) 102 751 826 v12 (by decide)
  have v14 : D 343 ≠ 1380 :=
    excluded_signed_third I D C (P 1986) 659 0 751 343 1380 (by decide) A.inside_1986_659 A.inside_1986_0 A.outside_1986_751 (by decide) (by decide)
  have independent : ¬ I.collinear 102 491 826 := by
    intro commonLine
    have needed := (E.sums 102 491 826 commonLine).1
    rw [show pairAxis 102 491 = 343 by decide,
      show tripleSum 102 491 826 = 1380 by decide] at needed
    exact v14 needed
  have planes : (I.translatePlane 102 (P 33)) = (P 149) :=
    I.uniquePlane (I.translatePlane 102 (P 33)) (P 149) 102 491 826 v9 v10 v13 v3 v0 v8 independent
  have v15 : I.member (I.translatePlane 102 (P 33)) 116 :=
    move_member_to_label I D E (P 33) 102 41 116 A.inside_33_41 (by decide)
  have v16 : I.member (P 149) 116 :=
    planes ▸ v15
  exact A.outside_149_116 v16

theorem not_343_901 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 343 ≠ 901 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 343 1314 343 901 974 1314 tested (by decide)
  have v0 : I.member (P 1303) 1468 :=
    (NativeBinary.line_membership_iff I D C E (P 1303) 1784 568 1468 974 901 A.inside_1303_1784 sideA (by decide)).mp A.inside_1303_568
  have v1 : I.member (P 1303) 1821 :=
    (NativeBinary.line_membership_iff I D C E (P 1303) 1468 0 1821 749 1102 v0 A.signed_749 (by decide)).mp A.inside_1303_0
  have v2 : I.member (P 1303) 1659 :=
    (NativeBinary.line_membership_iff I D C E (P 1303) 1821 122 1659 1217 1055 v1 A.signed_1217 (by decide)).mp A.inside_1303_122
  have v3 : I.member (P 1303) 970 :=
    (NativeBinary.line_membership_iff I D C E (P 1303) 1659 568 970 1456 650 v2 A.signed_1456 (by decide)).mp A.inside_1303_568
  have v4 : I.member (P 33) 974 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 974 343 901 A.inside_33_659 tested (by decide)).mp A.inside_33_0
  have v5 : I.member (P 33) 970 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 974 284 970 807 2108 v4 A.signed_807 (by decide)).mp A.inside_33_284
  have v6 : I.member (I.translatePlane 0 (P 33)) 970 :=
    move_member_to_label I D E (P 33) 0 970 970 v5 (by decide)
  have v7 : I.member (I.translatePlane 0 (P 33)) 0 :=
    move_member_to_label I D E (P 33) 0 0 0 A.inside_33_0 (by decide)
  have v8 : I.member (I.translatePlane 0 (P 33)) 49 :=
    move_member_to_label I D E (P 33) 0 49 49 A.inside_33_49 (by decide)
  have v9 : D 970 ≠ 902 :=
    excluded_signed_third I D C (P 106) 1857 1142 1179 970 902 (by decide) A.inside_106_1857 A.inside_106_1142 A.outside_106_1179 (by decide) (by decide)
  have independent : ¬ I.collinear 970 0 49 := by
    intro commonLine
    have needed := (E.sums 970 0 49 commonLine).1
    rw [show pairAxis 970 0 = 970 by decide,
      show tripleSum 970 0 49 = 902 by decide] at needed
    exact v9 needed
  have planes : (I.translatePlane 0 (P 33)) = (P 1303) :=
    I.uniquePlane (I.translatePlane 0 (P 33)) (P 1303) 970 0 49 v6 v7 v8 v3 A.inside_1303_0 A.inside_1303_49 independent
  have v10 : I.member (I.translatePlane 0 (P 33)) 41 :=
    move_member_to_label I D E (P 33) 0 41 41 A.inside_33_41 (by decide)
  have v11 : I.member (P 1303) 41 :=
    planes ▸ v10
  exact A.outside_1303_41 v11

theorem not_343_960 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 343 ≠ 960 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 343 1376 343 960 1033 1376 tested (by decide)
  have v0 : I.member (P 483) 659 :=
    (NativeBinary.line_membership_iff I D C E (P 483) 1033 0 659 1033 960 A.inside_483_1033 sideA (by decide)).mp A.inside_483_0
  have v1 : I.member (P 483) 1307 :=
    (NativeBinary.line_membership_iff I D C E (P 483) 659 578 1307 81 810 v0 A.signed_81 (by decide)).mp A.inside_483_578
  have v2 : I.member (P 483) 617 :=
    (NativeBinary.line_membership_iff I D C E (P 483) 1307 1033 617 364 2108 v1 A.signed_364 (by decide)).mp A.inside_483_1033
  have v3 : I.member (P 483) 710 :=
    (NativeBinary.line_membership_iff I D C E (P 483) 617 372 710 245 607 v2 A.signed_245 (by decide)).mp A.inside_483_372
  have v4 : I.member (P 483) 1425 :=
    (NativeBinary.line_membership_iff I D C E (P 483) 710 1307 1425 930 1621 v3 A.signed_930 (by decide)).mp v1
  have v5 : I.member (P 483) 1416 :=
    (NativeBinary.line_membership_iff I D C E (P 483) 1425 0 1416 1425 1842 v4 A.signed_1425 (by decide)).mp A.inside_483_0
  have v6 : I.member (P 33) 1033 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 1033 343 960 A.inside_33_659 tested (by decide)).mp A.inside_33_0
  have v7 : I.member (P 33) 1749 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1033 172 1749 1131 650 v6 A.signed_1131 (by decide)).mp A.inside_33_172
  have v8 : I.member (P 33) 1508 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1749 49 1508 1216 972 v7 A.signed_1216 (by decide)).mp A.inside_33_49
  have v9 : I.member (P 33) 2124 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1508 659 2124 1455 1102 v8 A.signed_1455 (by decide)).mp A.inside_33_659
  have v10 : I.member (I.translatePlane 1506 (P 33)) 1416 :=
    move_member_to_label I D E (P 33) 1506 2124 1416 v9 (by decide)
  have v11 : I.member (P 33) 2105 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1749 284 2105 749 1102 v7 A.signed_749 (by decide)).mp A.inside_33_284
  have v12 : I.member (I.translatePlane 1506 (P 33)) 1307 :=
    move_member_to_label I D E (P 33) 1506 2105 1307 v11 (by decide)
  have v13 : I.member (P 33) 1500 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1508 41 1500 747 742 v8 A.signed_747 (by decide)).mp A.inside_33_41
  have v14 : I.member (I.translatePlane 1506 (P 33)) 783 :=
    move_member_to_label I D E (P 33) 1506 1500 783 v13 (by decide)
  have v15 : D 112 ≠ 266 :=
    excluded_signed_third I D C (P 410) 112 0 478 112 266 (by decide) A.inside_410_112 A.inside_410_0 A.outside_410_478 (by decide) (by decide)
  have independent : ¬ I.collinear 1416 1307 783 := by
    intro commonLine
    have needed := (E.sums 1416 1307 783 commonLine).1
    rw [show pairAxis 1416 1307 = 112 by decide,
      show tripleSum 1416 1307 783 = 266 by decide] at needed
    exact v15 needed
  have planes : (I.translatePlane 1506 (P 33)) = (P 483) :=
    I.uniquePlane (I.translatePlane 1506 (P 33)) (P 483) 1416 1307 783 v10 v12 v14 v5 v1 A.inside_483_783 independent
  have v16 : I.member (I.translatePlane 1506 (P 33)) 1520 :=
    move_member_to_label I D E (P 33) 1506 41 1520 A.inside_33_41 (by decide)
  have v17 : I.member (P 483) 1520 :=
    planes ▸ v16
  exact A.outside_483_1520 v17

theorem not_465_1071 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) : D 465 ≠ 1071 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 465 939 465 1071 1293 939 tested (by decide)
  have v0 : I.member (P 33) 1196 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 1196 465 1071 A.inside_33_659 tested (by decide)).mp A.inside_33_284
  have v1 : I.member (P 55) 1608 :=
    (NativeBinary.line_membership_iff I D C E (P 55) 1740 0 1608 1293 1071 A.inside_55_1740 sideA (by decide)).mp A.inside_55_0
  have v2 : I.member (I.translatePlane 953 (P 55)) 41 :=
    move_member_to_label I D E (P 55) 953 1608 41 v1 (by decide)
  have v3 : I.member (I.translatePlane 953 (P 55)) 172 :=
    move_member_to_label I D E (P 55) 953 1499 172 A.inside_55_1499 (by decide)
  have v4 : I.member (I.translatePlane 953 (P 55)) 1196 :=
    move_member_to_label I D E (P 55) 953 243 1196 A.inside_55_243 (by decide)
  have v5 : D 112 ≠ 1073 :=
    excluded_signed_third I D C (P 37) 122 10 1034 112 1073 (by decide) A.inside_37_122 A.inside_37_10 A.outside_37_1034 (by decide) (by decide)
  have independent : ¬ I.collinear 41 172 1196 := by
    intro commonLine
    have needed := (E.sums 41 172 1196 commonLine).1
    rw [show pairAxis 41 172 = 112 by decide,
      show tripleSum 41 172 1196 = 1073 by decide] at needed
    exact v5 needed
  have planes : (I.translatePlane 953 (P 55)) = (P 33) :=
    I.uniquePlane (I.translatePlane 953 (P 55)) (P 33) 41 172 1196 v2 v3 v4 A.inside_33_41 A.inside_33_172 v0 independent
  have v6 : I.member (I.translatePlane 953 (P 55)) 953 :=
    move_member_to_label I D E (P 55) 953 0 953 A.inside_55_0 (by decide)
  have v7 : I.member (P 33) 953 :=
    planes ▸ v6
  have v8 : I.member (P 33) 971 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 953 284 971 1425 1842 v7 A.signed_1425 (by decide)).mp A.inside_33_284
  have v9 : I.member (P 33) 729 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 971 41 729 930 1621 v8 A.signed_930 (by decide)).mp A.inside_33_41
  have v10 : I.member (I.translatePlane 953 (P 55)) 900 :=
    move_member_to_label I D E (P 55) 953 40 900 A.inside_55_40 (by decide)
  have v11 : I.member (P 33) 900 :=
    planes ▸ v10
  have v12 : I.member (P 33) 893 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 729 900 893 99 92 v9 A.signed_99 (by decide)).mp v11
  exact A.outside_33_893 v12

theorem not_of_prior_465_1221 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (A : Original I D P) (prior : D 112 ≠ 1223) : D 465 ≠ 1221 := by
  intro tested
  obtain ⟨sideA, sideB⟩ := orbit_sides I D C E 465 1080 465 1221 948 1080 tested (by decide)
  have v0 : I.member (P 71) 460 :=
    (NativeBinary.line_membership_iff I D C E (P 71) 1084 4 460 1080 1221 A.inside_71_1084 sideB (by decide)).mp A.inside_71_4
  have v1 : I.member (I.translatePlane 458 (P 33)) 460 :=
    move_member_to_label I D E (P 33) 458 41 460 A.inside_33_41 (by decide)
  have v2 : I.member (I.translatePlane 458 (P 33)) 357 :=
    move_member_to_label I D E (P 33) 458 172 357 A.inside_33_172 (by decide)
  have v3 : I.member (P 33) 1364 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 1364 465 1221 A.inside_33_659 tested (by decide)).mp A.inside_33_284
  have v4 : I.member (I.translatePlane 458 (P 33)) 730 :=
    move_member_to_label I D E (P 33) 458 1364 730 v3 (by decide)
  have independent : ¬ I.collinear 460 357 730 := by
    intro commonLine
    have needed := (E.sums 460 357 730 commonLine).1
    rw [show pairAxis 460 357 = 112 by decide,
      show tripleSum 460 357 730 = 1223 by decide] at needed
    exact prior needed
  have planes : (I.translatePlane 458 (P 33)) = (P 71) :=
    I.uniquePlane (I.translatePlane 458 (P 33)) (P 71) 460 357 730 v1 v2 v4 v0 A.inside_71_357 A.inside_71_730 independent
  have v5 : I.member (I.translatePlane 458 (P 33)) 458 :=
    move_member_to_label I D E (P 33) 458 0 458 A.inside_33_0 (by decide)
  have v6 : I.member (P 71) 458 :=
    planes ▸ v5
  exact A.outside_71_458 v6

end PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple

#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_36_294
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_41_2039
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_49_591
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_49_717
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_of_prior_49_1458
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_93_259
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_129_359
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_147_563
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_258_1590
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_265_188
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_343_901
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_343_960
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_465_1071
#print axioms PlaneTranslateCertificate.JunctionFamily.ForbiddenTriple.not_of_prior_465_1221
