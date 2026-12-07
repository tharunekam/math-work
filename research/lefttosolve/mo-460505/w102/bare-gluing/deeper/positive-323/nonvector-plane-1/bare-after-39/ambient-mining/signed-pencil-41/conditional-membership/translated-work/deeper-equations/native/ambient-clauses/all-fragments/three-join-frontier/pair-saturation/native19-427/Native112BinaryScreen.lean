import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily.Native112Screen

/-- Original marked incidences and bare signed directions used by the 81 verified cases. -/
structure Facts {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (P : Nat → Plane) : Prop where
  inside_33_0 : I.member (P 33) 0
  outside_33_11 : ¬ I.member (P 33) 11
  outside_33_30 : ¬ I.member (P 33) 30
  outside_33_35 : ¬ I.member (P 33) 35
  inside_33_41 : I.member (P 33) 41
  outside_33_43 : ¬ I.member (P 33) 43
  inside_33_49 : I.member (P 33) 49
  outside_33_50 : ¬ I.member (P 33) 50
  outside_33_68 : ¬ I.member (P 33) 68
  outside_33_80 : ¬ I.member (P 33) 80
  outside_33_101 : ¬ I.member (P 33) 101
  outside_33_143 : ¬ I.member (P 33) 143
  outside_33_150 : ¬ I.member (P 33) 150
  inside_33_172 : I.member (P 33) 172
  outside_33_256 : ¬ I.member (P 33) 256
  inside_33_284 : I.member (P 33) 284
  outside_33_292 : ¬ I.member (P 33) 292
  outside_33_323 : ¬ I.member (P 33) 323
  outside_33_359 : ¬ I.member (P 33) 359
  outside_33_363 : ¬ I.member (P 33) 363
  outside_33_381 : ¬ I.member (P 33) 381
  outside_33_395 : ¬ I.member (P 33) 395
  outside_33_402 : ¬ I.member (P 33) 402
  outside_33_404 : ¬ I.member (P 33) 404
  outside_33_453 : ¬ I.member (P 33) 453
  outside_33_472 : ¬ I.member (P 33) 472
  outside_33_486 : ¬ I.member (P 33) 486
  outside_33_636 : ¬ I.member (P 33) 636
  outside_33_644 : ¬ I.member (P 33) 644
  outside_33_648 : ¬ I.member (P 33) 648
  inside_33_652 : I.member (P 33) 652
  inside_33_659 : I.member (P 33) 659
  outside_33_667 : ¬ I.member (P 33) 667
  outside_33_672 : ¬ I.member (P 33) 672
  outside_33_684 : ¬ I.member (P 33) 684
  outside_33_686 : ¬ I.member (P 33) 686
  outside_33_710 : ¬ I.member (P 33) 710
  outside_33_740 : ¬ I.member (P 33) 740
  outside_33_770 : ¬ I.member (P 33) 770
  outside_33_809 : ¬ I.member (P 33) 809
  outside_33_940 : ¬ I.member (P 33) 940
  outside_33_969 : ¬ I.member (P 33) 969
  outside_33_1009 : ¬ I.member (P 33) 1009
  outside_33_1081 : ¬ I.member (P 33) 1081
  outside_33_1106 : ¬ I.member (P 33) 1106
  outside_33_1184 : ¬ I.member (P 33) 1184
  outside_33_1270 : ¬ I.member (P 33) 1270
  outside_33_1339 : ¬ I.member (P 33) 1339
  outside_33_1344 : ¬ I.member (P 33) 1344
  outside_33_1380 : ¬ I.member (P 33) 1380
  outside_33_1459 : ¬ I.member (P 33) 1459
  outside_33_1483 : ¬ I.member (P 33) 1483
  outside_33_1485 : ¬ I.member (P 33) 1485
  outside_33_1506 : ¬ I.member (P 33) 1506
  outside_33_1510 : ¬ I.member (P 33) 1510
  outside_33_1520 : ¬ I.member (P 33) 1520
  outside_33_1531 : ¬ I.member (P 33) 1531
  outside_33_1536 : ¬ I.member (P 33) 1536
  outside_33_1538 : ¬ I.member (P 33) 1538
  outside_33_1549 : ¬ I.member (P 33) 1549
  outside_33_1617 : ¬ I.member (P 33) 1617
  outside_33_1680 : ¬ I.member (P 33) 1680
  outside_33_1862 : ¬ I.member (P 33) 1862
  outside_33_1903 : ¬ I.member (P 33) 1903
  outside_33_2114 : ¬ I.member (P 33) 2114
  outside_33_2145 : ¬ I.member (P 33) 2145
  outside_33_2179 : ¬ I.member (P 33) 2179
  inside_578_0 : I.member (P 578) 0
  inside_578_16 : I.member (P 578) 16
  inside_578_361 : I.member (P 578) 361
  inside_578_786 : I.member (P 578) 786
  inside_578_886 : I.member (P 578) 886
  outside_578_2021 : ¬ I.member (P 578) 2021
  inside_578_2152 : I.member (P 578) 2152
  label_1 : D 1 = 0
  label_5 : D 5 = 32
  label_15 : D 15 = 255
  label_17 : D 17 = 742
  label_27 : D 27 = 32
  label_29 : D 29 = 392
  label_45 : D 45 = 281
  label_47 : D 47 = 765
  label_82 : D 82 = 92
  label_83 : D 83 = 108
  label_121 : D 121 = 1621
  label_249 : D 249 = 255
  label_364 : D 364 = 2108
  label_729 : D 729 = 810
  label_730 : D 730 = 734
  label_731 : D 731 = 972
  label_735 : D 735 = 734
  label_737 : D 737 = 742
  label_747 : D 747 = 742
  label_748 : D 748 = 765
  label_749 : D 749 = 1102
  label_783 : D 783 = 999
  label_785 : D 785 = 765
  label_808 : D 808 = 1621
  label_892 : D 892 = 483
  label_932 : D 932 = 2049
  label_1131 : D 1131 = 650
  label_1420 : D 1420 = 1856
  label_1425 : D 1425 = 1842
  label_1426 : D 1426 = 1788
  label_1445 : D 1445 = 1788
  label_1456 : D 1456 = 650

private theorem case_12_1427 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 12 ≠ 1427 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1415_1427 : D 1415 = 1427 :=
    (orbit_sides I D C E 12 1415 12 1427 1412 1415 secondary (by decide)).2
  have step_5 : I.member (P 33) 1520 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 652 1520 1415 1427 step_4 orbit_1415_1427 (by decide)).mp F.inside_33_652
  exact F.outside_33_1520 step_5

private theorem case_12_1852 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 12 ≠ 1852 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1415_1852 : D 1415 = 1852 :=
    (orbit_sides I D C E 12 1840 12 1852 1415 1412 secondary (by decide)).1
  have step_5 : I.member (P 33) 667 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 652 667 1415 1852 step_4 orbit_1415_1852 (by decide)).mp F.inside_33_652
  exact F.outside_33_667 step_5

private theorem case_14_341 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 14 ≠ 341 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : ¬ I.member (P 33) 654 := fun member =>
    F.outside_33_648 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 648 654 1420 1856 step_5 F.label_1420 (by decide)).mpr member)
  have orbit_343_341 : D 343 = 341 :=
    (orbit_sides I D C E 14 327 14 341 343 327 secondary (by decide)).1
  have step_7 : I.member (P 33) 654 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 0 654 343 341 F.inside_33_659 orbit_343_341 (by decide)).mp F.inside_33_0
  exact step_6 step_7

private theorem case_30_1619 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 30 ≠ 1619 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have step_6 : ¬ I.member (P 33) 237 := fun member =>
    F.outside_33_1009 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 237 1009 892 483 step_4 F.label_892 (by decide)).mp member)
  have step_7 : ¬ I.member (P 33) 212 := fun member =>
    step_6 ((NativeBinary.line_membership_iff I D C E (P 33) 49 212 237 83 108 F.inside_33_49 F.label_83 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 202 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 41 202 212 82 92 F.inside_33_41 F.label_82 (by decide)).mp member)
  have orbit_961_1619 : D 961 = 1619 :=
    (orbit_sides I D C E 30 1589 30 1619 901 961 secondary (by decide)).2
  have step_9 : I.member (P 33) 202 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 202 961 1619 step_5 orbit_961_1619 (by decide)).mp F.inside_33_172
  exact step_8 step_9

private theorem case_32_1041 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 32 ≠ 1041 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_983_1041 : D 983 = 1041 :=
    (orbit_sides I D C E 32 1012 32 1041 983 1012 secondary (by decide)).1
  have step_7 : I.member (P 33) 1459 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 284 1459 983 1041 step_6 orbit_983_1041 (by decide)).mp F.inside_33_284
  exact F.outside_33_1459 step_7

private theorem case_43_1458 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 43 ≠ 1458 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_772_1458 : D 772 = 1458 :=
    (orbit_sides I D C E 43 1535 43 1458 806 772 secondary (by decide)).2
  have step_5 : I.member (P 33) 43 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 0 43 772 1458 step_4 orbit_772_1458 (by decide)).mp F.inside_33_0
  exact F.outside_33_43 step_5

private theorem case_44_731 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 44 ≠ 731 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : ¬ I.member (P 33) 1508 := fun member =>
    F.outside_33_1510 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1508 1510 27 32 step_4 F.label_27 (by decide)).mp member)
  have step_6 : ¬ I.member (P 33) 1500 := fun member =>
    step_5 ((NativeBinary.line_membership_iff I D C E (P 33) 41 1500 1508 737 742 F.inside_33_41 F.label_737 (by decide)).mp member)
  have orbit_772_731 : D 772 = 731 :=
    (orbit_sides I D C E 44 804 44 731 772 804 secondary (by decide)).1
  have step_7 : I.member (P 33) 1500 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 0 1500 772 731 step_4 orbit_772_731 (by decide)).mp F.inside_33_0
  exact step_6 step_7

private theorem case_44_1427 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 44 ≠ 1427 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_1432_1427 : D 1432 = 1427 :=
    (orbit_sides I D C E 44 1392 44 1427 1432 1392 secondary (by decide)).1
  have step_7 : I.member (P 33) 1483 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 652 1483 1432 1427 step_6 orbit_1432_1427 (by decide)).mp F.inside_33_652
  exact F.outside_33_1483 step_7

private theorem case_44_1852 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 44 ≠ 1852 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_1432_1852 : D 1432 = 1852 :=
    (orbit_sides I D C E 44 1811 44 1852 1392 1432 secondary (by decide)).2
  have step_7 : I.member (P 33) 684 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 652 684 1432 1852 step_6 orbit_1432_1852 (by decide)).mp F.inside_33_652
  exact F.outside_33_684 step_7

private theorem case_49_729 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 49 ≠ 729 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : ¬ I.member (P 33) 1062 := fun member =>
    F.outside_33_1506 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1062 1506 1425 1842 step_6 F.label_1425 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 1489 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1062 1489 1445 1788 step_5 F.label_1445 (by decide)).mpr member)
  have step_9 : ¬ I.member (P 33) 1490 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1489 1490 1 0 step_6 F.label_1 (by decide)).mpr member)
  have step_10 : ¬ I.member (P 33) 1750 := fun member =>
    step_9 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1490 1750 45 281 step_5 F.label_45 (by decide)).mpr member)
  have step_11 : ¬ I.member (P 33) 1640 := fun member =>
    step_10 ((NativeBinary.line_membership_iff I D C E (P 33) 172 1640 1750 749 1102 F.inside_33_172 F.label_749 (by decide)).mp member)
  have step_12 : ¬ I.member (P 33) 800 := fun member =>
    step_11 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 800 1640 808 1621 step_6 F.label_808 (by decide)).mp member)
  have step_13 : I.member (P 33) 800 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 800 49 729 F.inside_33_49 secondary (by decide)).mp F.inside_33_0
  exact step_12 step_13

private theorem case_49_1459 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 49 ≠ 1459 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : ¬ I.member (P 33) 1527 := fun member =>
    F.outside_33_68 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 68 1527 747 742 step_5 F.label_747 (by decide)).mpr member)
  have step_7 : I.member (P 33) 1527 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 1527 49 1459 F.inside_33_49 secondary (by decide)).mp F.inside_33_0
  exact step_6 step_7

private theorem case_49_1618 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 49 ≠ 1618 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : ¬ I.member (P 33) 1569 := fun member =>
    F.outside_33_30 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 30 1569 729 810 step_6 F.label_729 (by decide)).mpr member)
  have step_8 : I.member (P 33) 1569 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 0 1569 49 1618 F.inside_33_49 secondary (by decide)).mp F.inside_33_0
  exact step_7 step_8

private theorem case_50_891 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 50 ≠ 891 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_961_891 : D 961 = 891 :=
    (orbit_sides I D C E 50 961 50 891 941 961 secondary (by decide)).2
  have step_6 : I.member (P 33) 1538 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 1538 961 891 step_5 orbit_961_891 (by decide)).mp F.inside_33_172
  exact F.outside_33_1538 step_6

private theorem case_85_1254 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 85 ≠ 1254 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1415_1254 : D 1415 = 1254 :=
    (orbit_sides I D C E 85 1415 85 1254 1339 1415 secondary (by decide)).2
  have step_5 : I.member (P 33) 1617 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 652 1617 1415 1254 step_4 orbit_1415_1254 (by decide)).mp F.inside_33_652
  exact F.outside_33_1617 step_5

private theorem case_114_903 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 114 ≠ 903 := by
  intro secondary
  have orbit_944_1637 : D 944 = 1637 :=
    (orbit_sides I D C E 112 1606 112 1637 801 944 root (by decide)).2
  have step_6 : ¬ I.member (P 578) 1220 := fun member =>
    F.outside_578_2021 ((NativeBinary.line_membership_iff I D C E (P 578) 2152 1220 2021 944 1637 F.inside_578_2152 orbit_944_1637 (by decide)).mp member)
  have step_7 : ¬ I.member (P 578) 127 := fun member =>
    step_6 ((NativeBinary.line_membership_iff I D C E (P 578) 786 127 1220 932 2049 F.inside_578_786 F.label_932 (by decide)).mp member)
  have step_8 : ¬ I.member (P 578) 121 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 578) 361 121 127 249 255 F.inside_578_361 F.label_249 (by decide)).mp member)
  have orbit_879_903 : D 879 = 903 :=
    (orbit_sides I D C E 114 879 114 903 765 879 secondary (by decide)).2
  have step_9 : I.member (P 578) 121 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 886 16 121 879 903 F.inside_578_886 orbit_879_903 (by decide)).mp F.inside_578_16
  exact step_8 step_9

private theorem case_133_1683 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 133 ≠ 1683 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_961_1683 : D 961 = 1683 :=
    (orbit_sides I D C E 133 1589 133 1683 734 961 secondary (by decide)).2
  have step_6 : I.member (P 33) 35 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 35 961 1683 step_5 orbit_961_1683 (by decide)).mp F.inside_33_172
  exact F.outside_33_35 step_6

private theorem case_141_891 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 141 ≠ 891 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_789_891 : D 789 = 891 :=
    (orbit_sides I D C E 141 840 141 891 789 840 secondary (by decide)).1
  have step_7 : I.member (P 33) 1680 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 0 1680 789 891 step_6 orbit_789_891 (by decide)).mp F.inside_33_0
  exact F.outside_33_1680 step_7

private theorem case_151_1131 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 151 ≠ 1131 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_983_1131 : D 983 = 1131 :=
    (orbit_sides I D C E 151 983 151 1131 1165 983 secondary (by decide)).2
  have step_7 : I.member (P 33) 1549 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 284 1549 983 1131 step_6 orbit_983_1131 (by decide)).mp F.inside_33_284
  exact F.outside_33_1549 step_7

private theorem case_255_958 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 255 ≠ 958 := by
  intro secondary
  have step_6 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_7 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_6
  have step_8 : ¬ I.member (P 33) 1751 := fun member =>
    F.outside_33_50 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 50 1751 783 999 step_6 F.label_783 (by decide)).mpr member)
  have step_9 : ¬ I.member (P 33) 1743 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 284 1743 1751 737 742 F.inside_33_284 F.label_737 (by decide)).mp member)
  have orbit_1432_958 : D 1432 = 958 :=
    (orbit_sides I D C E 255 1432 255 958 1213 1432 secondary (by decide)).2
  have step_10 : I.member (P 33) 1743 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 652 1743 1432 958 step_7 orbit_1432_958 (by decide)).mp F.inside_33_652
  exact step_9 step_10

private theorem case_255_965 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 255 ≠ 965 := by
  intro secondary
  have step_6 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_7 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_6
  have step_8 : ¬ I.member (P 33) 1751 := fun member =>
    F.outside_33_50 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 50 1751 783 999 step_6 F.label_783 (by decide)).mpr member)
  have step_9 : ¬ I.member (P 33) 1743 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 284 1743 1751 737 742 F.inside_33_284 F.label_737 (by decide)).mp member)
  have orbit_1448_965 : D 1448 = 965 :=
    (orbit_sides I D C E 255 1448 255 965 1193 1448 secondary (by decide)).2
  have step_10 : I.member (P 33) 1743 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 659 1743 1448 965 step_7 orbit_1448_965 (by decide)).mp F.inside_33_659
  exact step_9 step_10

private theorem case_255_1035 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 255 ≠ 1035 := by
  intro secondary
  have step_6 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_7 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_6
  have step_8 : ¬ I.member (P 33) 1751 := fun member =>
    F.outside_33_50 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 50 1751 783 999 step_6 F.label_783 (by decide)).mpr member)
  have step_9 : ¬ I.member (P 33) 1743 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 284 1743 1751 737 742 F.inside_33_284 F.label_737 (by decide)).mp member)
  have orbit_789_1035 : D 789 = 1035 :=
    (orbit_sides I D C E 255 789 255 1035 1290 789 secondary (by decide)).2
  have step_10 : I.member (P 33) 1743 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 0 1743 789 1035 step_7 orbit_789_1035 (by decide)).mp F.inside_33_0
  exact step_9 step_10

private theorem case_258_225 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 258 ≠ 225 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : ¬ I.member (P 33) 75 := fun member =>
    F.outside_33_1536 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 75 1536 730 734 step_5 F.label_730 (by decide)).mp member)
  have step_7 : ¬ I.member (P 33) 385 := fun member =>
    step_6 ((NativeBinary.line_membership_iff I D C E (P 33) 49 75 385 29 392 F.inside_33_49 F.label_29 (by decide)).mpr member)
  have step_8 : I.member (P 33) 385 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 385 258 225 F.inside_33_652 secondary (by decide)).mp F.inside_33_172
  exact step_7 step_8

private theorem case_258_892 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 258 ≠ 892 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : ¬ I.member (P 33) 1079 := fun member =>
    F.outside_33_1485 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1079 1485 1420 1856 step_6 F.label_1420 (by decide)).mp member)
  have step_8 : I.member (P 33) 1079 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 1079 258 892 F.inside_33_652 secondary (by decide)).mp F.inside_33_172
  exact step_7 step_8

private theorem case_258_1312 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 258 ≠ 1312 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : ¬ I.member (P 33) 1666 := fun member =>
    F.outside_33_150 ((NativeBinary.line_membership_iff I D C E (P 33) 172 150 1666 112 1637 F.inside_33_172 root (by decide)).mpr member)
  have orbit_801_1637 : D 801 = 1637 :=
    (orbit_sides I D C E 112 1606 112 1637 801 944 root (by decide)).1
  have step_6 : ¬ I.member (P 33) 734 := fun member =>
    step_5 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 734 1666 801 1637 step_4 orbit_801_1637 (by decide)).mp member)
  have step_7 : I.member (P 33) 734 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 172 734 258 1312 F.inside_33_652 secondary (by decide)).mp F.inside_33_172
  exact step_6 step_7

private theorem case_273_1780 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 273 ≠ 1780 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_983_1780 : D 983 = 1780 :=
    (orbit_sides I D C E 273 1507 273 1780 983 800 secondary (by decide)).1
  have step_7 : I.member (P 33) 11 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 284 11 983 1780 step_6 orbit_983_1780 (by decide)).mp F.inside_33_284
  exact F.outside_33_11 step_7

private theorem case_279_154 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 279 ≠ 154 := by
  intro secondary
  have step_6 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_7 : ¬ I.member (P 33) 237 := fun member =>
    F.outside_33_1009 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 237 1009 892 483 step_6 F.label_892 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 212 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 49 212 237 83 108 F.inside_33_49 F.label_83 (by decide)).mp member)
  have step_9 : ¬ I.member (P 33) 202 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 41 202 212 82 92 F.inside_33_41 F.label_82 (by decide)).mp member)
  have orbit_479_154 : D 479 = 154 :=
    (orbit_sides I D C E 279 604 279 154 325 479 secondary (by decide)).2
  have step_10 : I.member (P 33) 202 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 202 479 154 F.inside_33_652 orbit_479_154 (by decide)).mp F.inside_33_284
  exact step_9 step_10

private theorem case_281_1769 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 281 ≠ 1769 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : ¬ I.member (P 33) 74 := fun member =>
    F.outside_33_1531 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 74 1531 735 734 step_5 F.label_735 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 47 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 49 47 74 5 32 F.inside_33_49 F.label_5 (by decide)).mp member)
  have step_9 : ¬ I.member (P 33) 281 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 41 47 281 15 255 F.inside_33_41 F.label_15 (by decide)).mpr member)
  have orbit_789_1769 : D 789 = 1769 :=
    (orbit_sides I D C E 281 1488 281 1769 989 789 secondary (by decide)).2
  have step_10 : I.member (P 33) 281 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 0 281 789 1769 step_6 orbit_789_1769 (by decide)).mp F.inside_33_0
  exact step_9 step_10

private theorem case_292_1780 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 292 ≠ 1780 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_789_1780 : D 789 = 1780 :=
    (orbit_sides I D C E 292 1488 292 1780 991 789 secondary (by decide)).2
  have step_7 : I.member (P 33) 292 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 0 292 789 1780 step_6 orbit_789_1780 (by decide)).mp F.inside_33_0
  exact F.outside_33_292 step_7

private theorem case_325_1881 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 325 ≠ 1881 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : ¬ I.member (P 33) 237 := fun member =>
    F.outside_33_1009 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 237 1009 892 483 step_5 F.label_892 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 212 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 49 212 237 83 108 F.inside_33_49 F.label_83 (by decide)).mp member)
  have step_9 : ¬ I.member (P 33) 202 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 41 202 212 82 92 F.inside_33_41 F.label_82 (by decide)).mp member)
  have orbit_983_1881 : D 983 = 1881 :=
    (orbit_sides I D C E 325 1559 325 1881 983 901 secondary (by decide)).1
  have step_10 : I.member (P 33) 202 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 284 202 983 1881 step_6 orbit_983_1881 (by decide)).mp F.inside_33_284
  exact step_9 step_10

private theorem case_327_774 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 327 ≠ 774 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1428_774 : D 1428 = 774 :=
    (orbit_sides I D C E 327 1428 327 774 1101 1428 secondary (by decide)).2
  have step_5 : I.member (P 33) 1862 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 659 1862 1428 774 step_4 orbit_1428_774 (by decide)).mp F.inside_33_659
  exact F.outside_33_1862 step_5

private theorem case_327_1916 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 327 ≠ 1916 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_961_1916 : D 961 = 1916 :=
    (orbit_sides I D C E 327 1589 327 1916 1036 961 secondary (by decide)).2
  have step_6 : I.member (P 33) 256 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 256 961 1916 step_5 orbit_961_1916 (by decide)).mp F.inside_33_172
  exact F.outside_33_256 step_6

private theorem case_327_2131 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 327 ≠ 2131 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_740_2131 : D 740 = 2131 :=
    (orbit_sides I D C E 327 1804 327 2131 740 1394 secondary (by decide)).1
  have step_6 : I.member (P 33) 686 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 41 686 740 2131 step_5 orbit_740_2131 (by decide)).mp F.inside_33_41
  exact F.outside_33_686 step_6

private theorem case_332_1513 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 332 ≠ 1513 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : ¬ I.member (P 33) 1842 := fun member =>
    F.outside_33_1506 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1506 1842 29 392 step_5 F.label_29 (by decide)).mpr member)
  have step_7 : I.member (P 33) 1842 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 0 1842 332 1513 F.inside_33_652 secondary (by decide)).mp F.inside_33_0
  exact step_6 step_7

private theorem case_342_1397 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 342 ≠ 1397 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_740_1397 : D 740 = 1397 :=
    (orbit_sides I D C E 342 1055 342 1397 740 1055 secondary (by decide)).1
  have step_6 : I.member (P 33) 2145 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 41 2145 740 1397 step_5 orbit_740_1397 (by decide)).mp F.inside_33_41
  exact F.outside_33_2145 step_6

private theorem case_369_1419 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 369 ≠ 1419 := by
  intro secondary
  have step_6 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_7 : ¬ I.member (P 33) 74 := fun member =>
    F.outside_33_1531 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 74 1531 735 734 step_6 F.label_735 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 47 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 49 47 74 5 32 F.inside_33_49 F.label_5 (by decide)).mp member)
  have step_9 : ¬ I.member (P 33) 748 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 0 47 748 47 765 F.inside_33_0 F.label_47 (by decide)).mpr member)
  have step_10 : I.member (P 33) 748 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 49 748 369 1419 F.inside_33_652 secondary (by decide)).mp F.inside_33_49
  exact step_9 step_10

private theorem case_369_1427 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 369 ≠ 1427 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : ¬ I.member (P 33) 735 := fun member =>
    F.outside_33_684 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 684 735 1456 650 step_5 F.label_1456 (by decide)).mpr member)
  have step_7 : I.member (P 33) 735 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 49 735 369 1427 F.inside_33_652 secondary (by decide)).mp F.inside_33_49
  exact step_6 step_7

private theorem case_369_1846 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 369 ≠ 1846 := by
  intro secondary
  have step_6 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_7 : ¬ I.member (P 33) 75 := fun member =>
    F.outside_33_1536 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 75 1536 730 734 step_6 F.label_730 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 385 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 49 75 385 29 392 F.inside_33_49 F.label_29 (by decide)).mpr member)
  have step_9 : ¬ I.member (P 33) 2156 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 659 385 2156 364 2108 F.inside_33_659 F.label_364 (by decide)).mpr member)
  have step_10 : I.member (P 33) 2156 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 49 2156 369 1846 F.inside_33_652 secondary (by decide)).mp F.inside_33_49
  exact step_9 step_10

private theorem case_372_1459 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 372 ≠ 1459 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_1448_1459 : D 1448 = 1459 :=
    (orbit_sides I D C E 372 2176 372 1459 1448 1103 secondary (by decide)).1
  have step_7 : I.member (P 33) 404 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 659 404 1448 1459 step_6 orbit_1448_1459 (by decide)).mp F.inside_33_659
  exact F.outside_33_404 step_7

private theorem case_377_1470 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 377 ≠ 1470 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_1432_1470 : D 1432 = 1470 :=
    (orbit_sides I D C E 377 2185 377 1470 1432 1094 secondary (by decide)).1
  have step_7 : I.member (P 33) 395 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 652 395 1432 1470 step_6 orbit_1432_1470 (by decide)).mp F.inside_33_652
  exact F.outside_33_395 step_7

private theorem case_377_1950 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 377 ≠ 1950 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_961_1950 : D 961 = 1950 :=
    (orbit_sides I D C E 377 1927 377 1950 961 1343 secondary (by decide)).1
  have step_6 : I.member (P 33) 644 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 644 961 1950 step_5 orbit_961_1950 (by decide)).mp F.inside_33_172
  exact F.outside_33_644 step_6

private theorem case_381_1835 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 381 ≠ 1835 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_772_1835 : D 772 = 1835 :=
    (orbit_sides I D C E 381 1535 381 1835 1063 772 secondary (by decide)).2
  have step_5 : I.member (P 33) 381 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 0 381 772 1835 step_4 orbit_772_1835 (by decide)).mp F.inside_33_0
  exact F.outside_33_381 step_5

private theorem case_390_1458 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 390 ≠ 1458 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1428_1458 : D 1428 = 1458 :=
    (orbit_sides I D C E 390 2157 390 1458 1428 1119 secondary (by decide)).1
  have step_5 : I.member (P 33) 359 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 659 359 1428 1458 step_4 orbit_1428_1458 (by decide)).mp F.inside_33_659
  exact F.outside_33_359 step_5

private theorem case_392_924 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 392 ≠ 924 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_983_924 : D 983 = 924 :=
    (orbit_sides I D C E 392 1372 392 924 983 1372 secondary (by decide)).1
  have step_7 : I.member (P 33) 2179 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 284 2179 983 924 step_6 orbit_983_924 (by decide)).mp F.inside_33_284
  exact F.outside_33_2179 step_7

private theorem case_400_2147 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 400 ≠ 2147 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1415_2147 : D 1415 = 2147 :=
    (orbit_sides I D C E 400 1855 400 2147 732 1415 secondary (by decide)).2
  have step_5 : I.member (P 33) 80 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 652 80 1415 2147 step_4 orbit_1415_2147 (by decide)).mp F.inside_33_652
  exact F.outside_33_80 step_5

private theorem case_402_1450 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 402 ≠ 1450 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_772_1450 : D 772 = 1450 :=
    (orbit_sides I D C E 402 1057 402 1450 772 1057 secondary (by decide)).1
  have step_5 : I.member (P 33) 2114 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 0 2114 772 1450 step_4 orbit_772_1450 (by decide)).mp F.inside_33_0
  exact F.outside_33_2114 step_5

private theorem case_402_1800 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 402 ≠ 1800 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_789_1800 : D 789 = 1800 :=
    (orbit_sides I D C E 402 1488 402 1800 1101 789 secondary (by decide)).2
  have step_7 : I.member (P 33) 402 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 0 402 789 1800 step_6 orbit_789_1800 (by decide)).mp F.inside_33_0
  exact F.outside_33_402 step_7

private theorem case_415_1133 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 415 ≠ 1133 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_961_1133 : D 961 = 1133 :=
    (orbit_sides I D C E 415 961 415 1133 1275 961 secondary (by decide)).2
  have step_6 : I.member (P 33) 1903 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 1903 961 1133 step_5 orbit_961_1133 (by decide)).mp F.inside_33_172
  exact F.outside_33_1903 step_6

private theorem case_415_2146 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 415 ≠ 2146 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_961_2146 : D 961 = 2146 :=
    (orbit_sides I D C E 415 1731 415 2146 961 1275 secondary (by decide)).1
  have step_6 : I.member (P 33) 486 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 486 961 2146 step_5 orbit_961_2146 (by decide)).mp F.inside_33_172
  exact F.outside_33_486 step_6

private theorem case_437_1780 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 437 ≠ 1780 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_961_1780 : D 961 = 1780 :=
    (orbit_sides I D C E 437 1589 437 1780 1062 961 secondary (by decide)).2
  have step_6 : I.member (P 33) 363 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 363 961 1780 step_5 orbit_961_1780 (by decide)).mp F.inside_33_172
  exact F.outside_33_363 step_6

private theorem case_440_2081 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 440 ≠ 2081 := by
  intro secondary
  have orbit_944_1637 : D 944 = 1637 :=
    (orbit_sides I D C E 112 1606 112 1637 801 944 root (by decide)).2
  have step_6 : ¬ I.member (P 578) 1220 := fun member =>
    F.outside_578_2021 ((NativeBinary.line_membership_iff I D C E (P 578) 2152 1220 2021 944 1637 F.inside_578_2152 orbit_944_1637 (by decide)).mp member)
  have step_7 : ¬ I.member (P 578) 127 := fun member =>
    step_6 ((NativeBinary.line_membership_iff I D C E (P 578) 786 127 1220 932 2049 F.inside_578_786 F.label_932 (by decide)).mp member)
  have step_8 : ¬ I.member (P 578) 121 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 578) 361 121 127 249 255 F.inside_578_361 F.label_249 (by decide)).mp member)
  have step_9 : ¬ I.member (P 578) 1617 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 578) 0 121 1617 121 1621 F.inside_578_0 F.label_121 (by decide)).mpr member)
  have orbit_1356_2081 : D 1356 = 2081 :=
    (orbit_sides I D C E 440 1893 440 2081 734 1356 secondary (by decide)).2
  have step_10 : I.member (P 578) 1617 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 2152 886 1617 1356 2081 F.inside_578_2152 orbit_1356_2081 (by decide)).mp F.inside_578_886
  exact step_9 step_10

private theorem case_453_1665 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 453 ≠ 1665 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1428_1665 : D 1428 = 1665 :=
    (orbit_sides I D C E 453 1950 453 1665 1428 975 secondary (by decide)).1
  have step_5 : I.member (P 33) 323 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 659 323 1428 1665 step_4 orbit_1428_1665 (by decide)).mp F.inside_33_659
  exact F.outside_33_323 step_5

private theorem case_453_1677 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 453 ≠ 1677 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1044_1677 : D 1044 = 1677 :=
    (orbit_sides I D C E 453 1980 453 1677 1389 1044 secondary (by decide)).2
  have step_5 : I.member (P 33) 710 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 284 710 1044 1677 step_4 orbit_1044_1677 (by decide)).mp F.inside_33_284
  exact F.outside_33_710 step_5

private theorem case_453_1806 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 453 ≠ 1806 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1044_1806 : D 1044 = 1806 :=
    (orbit_sides I D C E 453 1677 453 1806 1044 843 secondary (by decide)).1
  have step_5 : I.member (P 33) 101 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 284 101 1044 1806 step_4 orbit_1044_1806 (by decide)).mp F.inside_33_284
  exact F.outside_33_101 step_5

private theorem case_453_1880 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 453 ≠ 1880 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_772_1880 : D 772 = 1880 :=
    (orbit_sides I D C E 453 1535 453 1880 1189 772 secondary (by decide)).2
  have step_5 : I.member (P 33) 453 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 0 453 772 1880 step_4 orbit_772_1880 (by decide)).mp F.inside_33_0
  exact F.outside_33_453 step_5

private theorem case_453_2054 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 453 ≠ 2054 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_772_2054 : D 772 = 2054 :=
    (orbit_sides I D C E 453 1880 453 2054 772 1318 secondary (by decide)).1
  have step_5 : I.member (P 33) 636 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 0 636 772 2054 step_4 orbit_772_2054 (by decide)).mp F.inside_33_0
  exact F.outside_33_636 step_5

private theorem case_465_893 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 465 ≠ 893 := by
  intro secondary
  have step_6 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_7 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_6
  have step_8 : ¬ I.member (P 33) 799 := fun member =>
    F.outside_33_667 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 667 799 1456 650 step_7 F.label_1456 (by decide)).mpr member)
  have step_9 : I.member (P 33) 799 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 799 465 893 F.inside_33_659 secondary (by decide)).mp F.inside_33_284
  exact step_8 step_9

private theorem case_465_932 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 465 ≠ 932 := by
  intro secondary
  have step_7 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_8 : ¬ I.member (P 33) 74 := fun member =>
    F.outside_33_1531 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 74 1531 735 734 step_7 F.label_735 (by decide)).mp member)
  have step_9 : ¬ I.member (P 33) 47 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 49 47 74 5 32 F.inside_33_49 F.label_5 (by decide)).mp member)
  have step_10 : ¬ I.member (P 33) 748 := fun member =>
    step_9 ((NativeBinary.line_membership_iff I D C E (P 33) 0 47 748 47 765 F.inside_33_0 F.label_47 (by decide)).mpr member)
  have step_11 : I.member (P 33) 748 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 659 284 748 465 932 F.inside_33_659 secondary (by decide)).mp F.inside_33_284
  exact step_10 step_11

private theorem case_472_1642 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 472 ≠ 1642 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1044_1642 : D 1044 = 1642 :=
    (orbit_sides I D C E 472 1980 472 1642 1408 1044 secondary (by decide)).2
  have step_5 : I.member (P 33) 672 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 284 672 1044 1642 step_4 orbit_1044_1642 (by decide)).mp F.inside_33_284
  exact F.outside_33_672 step_5

private theorem case_472_1679 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 472 ≠ 1679 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_983_1679 : D 983 = 1679 :=
    (orbit_sides I D C E 472 1963 472 1679 1452 983 secondary (by decide)).2
  have step_7 : I.member (P 33) 672 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 284 672 983 1679 step_6 orbit_983_1679 (by decide)).mp F.inside_33_284
  exact F.outside_33_672 step_7

private theorem case_472_1896 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 472 ≠ 1896 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_772_1896 : D 772 = 1896 :=
    (orbit_sides I D C E 472 1535 472 1896 1154 772 secondary (by decide)).2
  have step_5 : I.member (P 33) 472 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 0 472 772 1896 step_4 orbit_772_1896 (by decide)).mp F.inside_33_0
  exact F.outside_33_472 step_5

private theorem case_474_1822 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 474 ≠ 1822 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_983_1822 : D 983 = 1822 :=
    (orbit_sides I D C E 474 1681 474 1822 983 842 secondary (by decide)).1
  have step_7 : I.member (P 33) 143 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 284 143 983 1822 step_6 orbit_983_1822 (by decide)).mp F.inside_33_284
  exact F.outside_33_143 step_7

private theorem case_475_1215 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 475 ≠ 1215 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : ¬ I.member (P 33) 1508 := fun member =>
    F.outside_33_1510 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1508 1510 27 32 step_5 F.label_27 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 1749 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 49 1508 1749 731 972 F.inside_33_49 F.label_731 (by decide)).mpr member)
  have step_9 : ¬ I.member (P 33) 2105 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 284 1749 2105 749 1102 F.inside_33_284 F.label_749 (by decide)).mpr member)
  have orbit_961_1215 : D 961 = 1215 :=
    (orbit_sides I D C E 475 1103 475 1215 961 1103 secondary (by decide)).1
  have step_10 : I.member (P 33) 2105 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 2105 961 1215 step_6 orbit_961_1215 (by decide)).mp F.inside_33_172
  exact step_9 step_10

private theorem case_475_1701 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 475 ≠ 1701 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_961_1701 : D 961 = 1701 :=
    (orbit_sides I D C E 475 1589 475 1701 1103 961 secondary (by decide)).2
  have step_6 : I.member (P 33) 404 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 404 961 1701 step_5 orbit_961_1701 (by decide)).mp F.inside_33_172
  exact F.outside_33_404 step_6

private theorem case_479_1901 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 479 ≠ 1901 := by
  intro secondary
  have step_6 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_7 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_6
  have step_8 : ¬ I.member (P 33) 1470 := fun member =>
    F.outside_33_1081 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1081 1470 1426 1788 step_6 F.label_1426 (by decide)).mpr member)
  have step_9 : ¬ I.member (P 33) 1706 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 1470 1706 45 281 step_7 F.label_45 (by decide)).mpr member)
  have step_10 : I.member (P 33) 1706 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 652 284 1706 479 1901 F.inside_33_652 secondary (by decide)).mp F.inside_33_284
  exact step_9 step_10

private theorem case_734_215 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 734 ≠ 215 := by
  intro secondary
  have orbit_944_1637 : D 944 = 1637 :=
    (orbit_sides I D C E 112 1606 112 1637 801 944 root (by decide)).2
  have step_7 : ¬ I.member (P 578) 1220 := fun member =>
    F.outside_578_2021 ((NativeBinary.line_membership_iff I D C E (P 578) 2152 1220 2021 944 1637 F.inside_578_2152 orbit_944_1637 (by decide)).mp member)
  have step_8 : ¬ I.member (P 578) 127 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 578) 786 127 1220 932 2049 F.inside_578_786 F.label_932 (by decide)).mp member)
  have step_9 : ¬ I.member (P 578) 121 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 578) 361 121 127 249 255 F.inside_578_361 F.label_249 (by decide)).mp member)
  have step_10 : ¬ I.member (P 578) 1617 := fun member =>
    step_9 ((NativeBinary.line_membership_iff I D C E (P 578) 0 121 1617 121 1621 F.inside_578_0 F.label_121 (by decide)).mpr member)
  have orbit_879_215 : D 879 = 215 :=
    (orbit_sides I D C E 734 1668 734 215 937 879 secondary (by decide)).2
  have step_11 : I.member (P 578) 1617 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 886 16 1617 879 215 F.inside_578_886 orbit_879_215 (by decide)).mp F.inside_578_16
  exact step_10 step_11

private theorem case_740_282 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 740 ≠ 282 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have step_6 : ¬ I.member (P 33) 1508 := fun member =>
    F.outside_33_1510 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1508 1510 27 32 step_4 F.label_27 (by decide)).mp member)
  have step_7 : ¬ I.member (P 33) 1749 := fun member =>
    step_6 ((NativeBinary.line_membership_iff I D C E (P 33) 49 1508 1749 731 972 F.inside_33_49 F.label_731 (by decide)).mpr member)
  have step_8 : ¬ I.member (P 33) 1033 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 172 1033 1749 1131 650 F.inside_33_172 F.label_1131 (by decide)).mp member)
  have step_9 : I.member (P 33) 1033 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 41 1033 740 282 step_5 secondary (by decide)).mp F.inside_33_41
  exact step_8 step_9

private theorem case_740_406 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 740 ≠ 406 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have step_6 : I.member (P 33) 1184 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 41 1184 740 406 step_5 secondary (by decide)).mp F.inside_33_41
  exact F.outside_33_1184 step_6

private theorem case_740_569 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 740 ≠ 569 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have step_6 : I.member (P 33) 1344 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 41 1344 740 569 step_5 secondary (by decide)).mp F.inside_33_41
  exact F.outside_33_1344 step_6

private theorem case_741_727 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 741 ≠ 727 := by
  intro secondary
  have step_6 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_7 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_6
  have step_8 : ¬ I.member (P 33) 787 := fun member =>
    F.outside_33_770 ((NativeBinary.line_membership_iff I D C E (P 33) 1488 770 787 748 765 step_7 F.label_748 (by decide)).mpr member)
  have step_9 : ¬ I.member (P 33) 750 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 750 787 785 765 step_6 F.label_785 (by decide)).mp member)
  have step_10 : ¬ I.member (P 33) 5 := fun member =>
    step_9 ((NativeBinary.line_membership_iff I D C E (P 33) 49 5 750 47 765 F.inside_33_49 F.label_47 (by decide)).mp member)
  have step_11 : ¬ I.member (P 33) 27 := fun member =>
    step_10 ((NativeBinary.line_membership_iff I D C E (P 33) 0 5 27 5 32 F.inside_33_0 F.label_5 (by decide)).mpr member)
  have step_12 : ¬ I.member (P 33) 774 := fun member =>
    step_11 ((NativeBinary.line_membership_iff I D C E (P 33) 49 27 774 17 742 F.inside_33_49 F.label_17 (by decide)).mpr member)
  have orbit_1432_727 : D 1432 = 727 :=
    (orbit_sides I D C E 741 2173 741 727 1432 1106 secondary (by decide)).1
  have step_13 : I.member (P 33) 774 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 652 774 1432 727 step_7 orbit_1432_727 (by decide)).mp F.inside_33_652
  exact step_12 step_13

private theorem case_765_618 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 765 ≠ 618 := by
  intro secondary
  have orbit_944_1637 : D 944 = 1637 :=
    (orbit_sides I D C E 112 1606 112 1637 801 944 root (by decide)).2
  have step_5 : ¬ I.member (P 578) 1220 := fun member =>
    F.outside_578_2021 ((NativeBinary.line_membership_iff I D C E (P 578) 2152 1220 2021 944 1637 F.inside_578_2152 orbit_944_1637 (by decide)).mp member)
  have step_6 : ¬ I.member (P 578) 127 := fun member =>
    step_5 ((NativeBinary.line_membership_iff I D C E (P 578) 786 127 1220 932 2049 F.inside_578_786 F.label_932 (by decide)).mp member)
  have step_7 : ¬ I.member (P 578) 121 := fun member =>
    step_6 ((NativeBinary.line_membership_iff I D C E (P 578) 361 121 127 249 255 F.inside_578_361 F.label_249 (by decide)).mp member)
  have orbit_1356_618 : D 1356 = 618 :=
    (orbit_sides I D C E 765 2040 765 618 1356 1155 secondary (by decide)).1
  have step_8 : I.member (P 578) 121 :=
    (NativeBinary.line_membership_iff I D C E (P 578) 2152 886 121 1356 618 F.inside_578_2152 orbit_1356_618 (by decide)).mp F.inside_578_886
  exact step_7 step_8

private theorem case_772_567 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 772 ≠ 567 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1339 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 0 1339 772 567 step_4 secondary (by decide)).mp F.inside_33_0
  exact F.outside_33_1339 step_5

private theorem case_789_241 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 789 ≠ 241 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : I.member (P 33) 940 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 0 940 789 241 step_6 secondary (by decide)).mp F.inside_33_0
  exact F.outside_33_940 step_7

private theorem case_789_490 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 789 ≠ 490 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : I.member (P 33) 1270 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 0 1270 789 490 step_6 secondary (by decide)).mp F.inside_33_0
  exact F.outside_33_1270 step_7

private theorem case_795_710 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 795 ≠ 710 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have orbit_1415_710 : D 1415 = 710 :=
    (orbit_sides I D C E 795 2129 795 710 1415 1069 secondary (by decide)).1
  have step_5 : I.member (P 33) 740 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 652 740 1415 710 step_4 orbit_1415_710 (by decide)).mp F.inside_33_652
  exact F.outside_33_740 step_5

private theorem case_797_167 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 797 ≠ 167 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : ¬ I.member (P 33) 1508 := fun member =>
    F.outside_33_1510 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1508 1510 27 32 step_5 F.label_27 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 1500 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 41 1500 1508 737 742 F.inside_33_41 F.label_737 (by decide)).mp member)
  have step_9 : ¬ I.member (P 33) 802 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 652 802 1500 1131 650 F.inside_33_652 F.label_1131 (by decide)).mp member)
  have orbit_961_167 : D 961 = 167 :=
    (orbit_sides I D C E 797 1665 797 167 961 873 secondary (by decide)).1
  have step_10 : I.member (P 33) 802 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 802 961 167 step_6 orbit_961_167 (by decide)).mp F.inside_33_172
  exact step_9 step_10

private theorem case_799_162 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 799 ≠ 162 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have orbit_961_162 : D 961 = 162 :=
    (orbit_sides I D C E 799 1670 799 162 961 880 secondary (by decide)).1
  have step_6 : I.member (P 33) 809 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 809 961 162 step_5 orbit_961_162 (by decide)).mp F.inside_33_172
  exact F.outside_33_809 step_6

private theorem case_879_569 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 879 ≠ 569 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have orbit_1448_569 : D 1448 = 569 :=
    (orbit_sides I D C E 879 1994 879 569 1448 1042 secondary (by decide)).1
  have step_7 : I.member (P 33) 969 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 659 969 1448 569 step_6 orbit_1448_569 (by decide)).mp F.inside_33_659
  exact F.outside_33_969 step_7

private theorem case_961_297 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 961 ≠ 297 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_4
  have step_6 : I.member (P 33) 1106 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 172 1106 961 297 step_5 secondary (by decide)).mp F.inside_33_172
  exact F.outside_33_1106 step_6

private theorem case_1044_122 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 1044 ≠ 122 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1339 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 284 1339 1044 122 step_4 secondary (by decide)).mp F.inside_33_284
  exact F.outside_33_1339 step_5

private theorem case_1044_163 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 1044 ≠ 163 := by
  intro secondary
  have step_4 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_5 : I.member (P 33) 1380 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1535 284 1380 1044 163 step_4 secondary (by decide)).mp F.inside_33_284
  exact F.outside_33_1380 step_5

private theorem case_1277_167 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : D 1277 ≠ 167 := by
  intro secondary
  have step_5 : I.member (P 33) 1535 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 41 172 1535 112 1637 F.inside_33_41 root (by decide)).mp F.inside_33_172
  have step_6 : I.member (P 33) 1488 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 49 1488 1535 748 765 F.inside_33_49 F.label_748 (by decide)).mpr step_5
  have step_7 : ¬ I.member (P 33) 1508 := fun member =>
    F.outside_33_1510 ((NativeBinary.line_membership_iff I D C E (P 33) 1535 1508 1510 27 32 step_5 F.label_27 (by decide)).mp member)
  have step_8 : ¬ I.member (P 33) 1749 := fun member =>
    step_7 ((NativeBinary.line_membership_iff I D C E (P 33) 49 1508 1749 731 972 F.inside_33_49 F.label_731 (by decide)).mpr member)
  have step_9 : ¬ I.member (P 33) 1033 := fun member =>
    step_8 ((NativeBinary.line_membership_iff I D C E (P 33) 172 1033 1749 1131 650 F.inside_33_172 F.label_1131 (by decide)).mp member)
  have orbit_1432_167 : D 1432 = 167 :=
    (orbit_sides I D C E 1277 1896 1277 167 1432 1353 secondary (by decide)).1
  have step_10 : I.member (P 33) 1033 :=
    (NativeBinary.line_membership_iff I D C E (P 33) 1488 652 1033 1432 167 step_6 orbit_1432_167 (by decide)).mp F.inside_33_652
  exact step_9 step_10

/-- Every candidate in the list is incompatible with the signed direction 112 ↦ 1637. -/
def alternatives : List (Nat × Nat) := [
  (12, 1427), (12, 1852), (14, 341), (30, 1619), (32, 1041), (43, 1458), (44, 731),
  (44, 1427), (44, 1852), (49, 729), (49, 1459), (49, 1618), (50, 891), (85, 1254),
  (114, 903), (133, 1683), (141, 891), (151, 1131), (255, 958), (255, 965), (255, 1035),
  (258, 225), (258, 892), (258, 1312), (273, 1780), (279, 154), (281, 1769), (292, 1780),
  (325, 1881), (327, 774), (327, 1916), (327, 2131), (332, 1513), (342, 1397), (369, 1419),
  (369, 1427), (369, 1846), (372, 1459), (377, 1470), (377, 1950), (381, 1835), (390, 1458),
  (392, 924), (400, 2147), (402, 1450), (402, 1800), (415, 1133), (415, 2146), (437, 1780),
  (440, 2081), (453, 1665), (453, 1677), (453, 1806), (453, 1880), (453, 2054), (465, 893),
  (465, 932), (472, 1642), (472, 1679), (472, 1896), (474, 1822), (475, 1215), (475, 1701),
  (479, 1901), (734, 215), (740, 282), (740, 406), (740, 569), (741, 727), (765, 618),
  (772, 567), (789, 241), (789, 490), (795, 710), (797, 167), (799, 162), (879, 569),
  (961, 297), (1044, 122), (1044, 163), (1277, 167)]

def Excluded (D : Nat → Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (axis, total) :: rest => D axis ≠ total ∧ Excluded D rest

set_option maxRecDepth 8192 in
theorem eighty_one_binary_exclusions {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane) (F : Facts I D P) (root : D 112 = 1637) : Excluded D alternatives := by
  exact ⟨
    case_12_1427 I D C E P F root,
    case_12_1852 I D C E P F root,
    case_14_341 I D C E P F root,
    case_30_1619 I D C E P F root,
    case_32_1041 I D C E P F root,
    case_43_1458 I D C E P F root,
    case_44_731 I D C E P F root,
    case_44_1427 I D C E P F root,
    case_44_1852 I D C E P F root,
    case_49_729 I D C E P F root,
    case_49_1459 I D C E P F root,
    case_49_1618 I D C E P F root,
    case_50_891 I D C E P F root,
    case_85_1254 I D C E P F root,
    case_114_903 I D C E P F root,
    case_133_1683 I D C E P F root,
    case_141_891 I D C E P F root,
    case_151_1131 I D C E P F root,
    case_255_958 I D C E P F root,
    case_255_965 I D C E P F root,
    case_255_1035 I D C E P F root,
    case_258_225 I D C E P F root,
    case_258_892 I D C E P F root,
    case_258_1312 I D C E P F root,
    case_273_1780 I D C E P F root,
    case_279_154 I D C E P F root,
    case_281_1769 I D C E P F root,
    case_292_1780 I D C E P F root,
    case_325_1881 I D C E P F root,
    case_327_774 I D C E P F root,
    case_327_1916 I D C E P F root,
    case_327_2131 I D C E P F root,
    case_332_1513 I D C E P F root,
    case_342_1397 I D C E P F root,
    case_369_1419 I D C E P F root,
    case_369_1427 I D C E P F root,
    case_369_1846 I D C E P F root,
    case_372_1459 I D C E P F root,
    case_377_1470 I D C E P F root,
    case_377_1950 I D C E P F root,
    case_381_1835 I D C E P F root,
    case_390_1458 I D C E P F root,
    case_392_924 I D C E P F root,
    case_400_2147 I D C E P F root,
    case_402_1450 I D C E P F root,
    case_402_1800 I D C E P F root,
    case_415_1133 I D C E P F root,
    case_415_2146 I D C E P F root,
    case_437_1780 I D C E P F root,
    case_440_2081 I D C E P F root,
    case_453_1665 I D C E P F root,
    case_453_1677 I D C E P F root,
    case_453_1806 I D C E P F root,
    case_453_1880 I D C E P F root,
    case_453_2054 I D C E P F root,
    case_465_893 I D C E P F root,
    case_465_932 I D C E P F root,
    case_472_1642 I D C E P F root,
    case_472_1679 I D C E P F root,
    case_472_1896 I D C E P F root,
    case_474_1822 I D C E P F root,
    case_475_1215 I D C E P F root,
    case_475_1701 I D C E P F root,
    case_479_1901 I D C E P F root,
    case_734_215 I D C E P F root,
    case_740_282 I D C E P F root,
    case_740_406 I D C E P F root,
    case_740_569 I D C E P F root,
    case_741_727 I D C E P F root,
    case_765_618 I D C E P F root,
    case_772_567 I D C E P F root,
    case_789_241 I D C E P F root,
    case_789_490 I D C E P F root,
    case_795_710 I D C E P F root,
    case_797_167 I D C E P F root,
    case_799_162 I D C E P F root,
    case_879_569 I D C E P F root,
    case_961_297 I D C E P F root,
    case_1044_122 I D C E P F root,
    case_1044_163 I D C E P F root,
    case_1277_167 I D C E P F root,
    True.intro⟩

end PlaneTranslateCertificate.JunctionFamily.Native112Screen

#print axioms PlaneTranslateCertificate.JunctionFamily.Native112Screen.eighty_one_binary_exclusions
