import Mathlib

namespace W160AllCells
open W160NinePacket W160NineMeaning W160CellCover

private theorem chunk (k start size : ℕ)
    (h : ((List.range size).all fun j => bankOK (start+j)) = true)
    (hlo : start ≤ k) (hhi : k < start+size) : bankOK k = true := by
  have hm : k-start ∈ List.range size := List.mem_range.mpr (by omega)
  have hpos : start+(k-start) = k := by omega
  simpa only [hpos] using List.all_eq_true.mp h _ hm

theorem bank_valid (k : ℕ) (hk : k < bank.size) : bankOK k = true := by
  change k < 817 at hk
  by_cases h0 : k < 408
  · by_cases h1 : k < 204
    · by_cases h2 : k < 96
      · by_cases h3 : k < 48
        · by_cases h4 : k < 24
          · by_cases h5 : k < 12
            · exact chunk k 0 12 bank_0 (by omega) (by omega)
            · exact chunk k 12 12 bank_12 (by omega) (by omega)
          · by_cases h5 : k < 36
            · exact chunk k 24 12 bank_24 (by omega) (by omega)
            · exact chunk k 36 12 bank_36 (by omega) (by omega)
        · by_cases h4 : k < 72
          · by_cases h5 : k < 60
            · exact chunk k 48 12 bank_48 (by omega) (by omega)
            · exact chunk k 60 12 bank_60 (by omega) (by omega)
          · by_cases h5 : k < 84
            · exact chunk k 72 12 bank_72 (by omega) (by omega)
            · exact chunk k 84 12 bank_84 (by omega) (by omega)
      · by_cases h3 : k < 144
        · by_cases h4 : k < 120
          · by_cases h5 : k < 108
            · exact chunk k 96 12 bank_96 (by omega) (by omega)
            · exact chunk k 108 12 bank_108 (by omega) (by omega)
          · by_cases h5 : k < 132
            · exact chunk k 120 12 bank_120 (by omega) (by omega)
            · exact chunk k 132 12 bank_132 (by omega) (by omega)
        · by_cases h4 : k < 168
          · by_cases h5 : k < 156
            · exact chunk k 144 12 bank_144 (by omega) (by omega)
            · exact chunk k 156 12 bank_156 (by omega) (by omega)
          · by_cases h5 : k < 180
            · exact chunk k 168 12 bank_168 (by omega) (by omega)
            · by_cases h6 : k < 192
              · exact chunk k 180 12 bank_180 (by omega) (by omega)
              · exact chunk k 192 12 bank_192 (by omega) (by omega)
    · by_cases h2 : k < 300
      · by_cases h3 : k < 252
        · by_cases h4 : k < 228
          · by_cases h5 : k < 216
            · exact chunk k 204 12 bank_204 (by omega) (by omega)
            · exact chunk k 216 12 bank_216 (by omega) (by omega)
          · by_cases h5 : k < 240
            · exact chunk k 228 12 bank_228 (by omega) (by omega)
            · exact chunk k 240 12 bank_240 (by omega) (by omega)
        · by_cases h4 : k < 276
          · by_cases h5 : k < 264
            · exact chunk k 252 12 bank_252 (by omega) (by omega)
            · exact chunk k 264 12 bank_264 (by omega) (by omega)
          · by_cases h5 : k < 288
            · exact chunk k 276 12 bank_276 (by omega) (by omega)
            · exact chunk k 288 12 bank_288 (by omega) (by omega)
      · by_cases h3 : k < 348
        · by_cases h4 : k < 324
          · by_cases h5 : k < 312
            · exact chunk k 300 12 bank_300 (by omega) (by omega)
            · exact chunk k 312 12 bank_312 (by omega) (by omega)
          · by_cases h5 : k < 336
            · exact chunk k 324 12 bank_324 (by omega) (by omega)
            · exact chunk k 336 12 bank_336 (by omega) (by omega)
        · by_cases h4 : k < 372
          · by_cases h5 : k < 360
            · exact chunk k 348 12 bank_348 (by omega) (by omega)
            · exact chunk k 360 12 bank_360 (by omega) (by omega)
          · by_cases h5 : k < 384
            · exact chunk k 372 12 bank_372 (by omega) (by omega)
            · by_cases h6 : k < 396
              · exact chunk k 384 12 bank_384 (by omega) (by omega)
              · exact chunk k 396 12 bank_396 (by omega) (by omega)
  · by_cases h1 : k < 612
    · by_cases h2 : k < 504
      · by_cases h3 : k < 456
        · by_cases h4 : k < 432
          · by_cases h5 : k < 420
            · exact chunk k 408 12 bank_408 (by omega) (by omega)
            · exact chunk k 420 12 bank_420 (by omega) (by omega)
          · by_cases h5 : k < 444
            · exact chunk k 432 12 bank_432 (by omega) (by omega)
            · exact chunk k 444 12 bank_444 (by omega) (by omega)
        · by_cases h4 : k < 480
          · by_cases h5 : k < 468
            · exact chunk k 456 12 bank_456 (by omega) (by omega)
            · exact chunk k 468 12 bank_468 (by omega) (by omega)
          · by_cases h5 : k < 492
            · exact chunk k 480 12 bank_480 (by omega) (by omega)
            · exact chunk k 492 12 bank_492 (by omega) (by omega)
      · by_cases h3 : k < 552
        · by_cases h4 : k < 528
          · by_cases h5 : k < 516
            · exact chunk k 504 12 bank_504 (by omega) (by omega)
            · exact chunk k 516 12 bank_516 (by omega) (by omega)
          · by_cases h5 : k < 540
            · exact chunk k 528 12 bank_528 (by omega) (by omega)
            · exact chunk k 540 12 bank_540 (by omega) (by omega)
        · by_cases h4 : k < 576
          · by_cases h5 : k < 564
            · exact chunk k 552 12 bank_552 (by omega) (by omega)
            · exact chunk k 564 12 bank_564 (by omega) (by omega)
          · by_cases h5 : k < 588
            · exact chunk k 576 12 bank_576 (by omega) (by omega)
            · by_cases h6 : k < 600
              · exact chunk k 588 12 bank_588 (by omega) (by omega)
              · exact chunk k 600 12 bank_600 (by omega) (by omega)
    · by_cases h2 : k < 720
      · by_cases h3 : k < 660
        · by_cases h4 : k < 636
          · by_cases h5 : k < 624
            · exact chunk k 612 12 bank_612 (by omega) (by omega)
            · exact chunk k 624 12 bank_624 (by omega) (by omega)
          · by_cases h5 : k < 648
            · exact chunk k 636 12 bank_636 (by omega) (by omega)
            · exact chunk k 648 12 bank_648 (by omega) (by omega)
        · by_cases h4 : k < 684
          · by_cases h5 : k < 672
            · exact chunk k 660 12 bank_660 (by omega) (by omega)
            · exact chunk k 672 12 bank_672 (by omega) (by omega)
          · by_cases h5 : k < 696
            · exact chunk k 684 12 bank_684 (by omega) (by omega)
            · by_cases h6 : k < 708
              · exact chunk k 696 12 bank_696 (by omega) (by omega)
              · exact chunk k 708 12 bank_708 (by omega) (by omega)
      · by_cases h3 : k < 768
        · by_cases h4 : k < 744
          · by_cases h5 : k < 732
            · exact chunk k 720 12 bank_720 (by omega) (by omega)
            · exact chunk k 732 12 bank_732 (by omega) (by omega)
          · by_cases h5 : k < 756
            · exact chunk k 744 12 bank_744 (by omega) (by omega)
            · exact chunk k 756 12 bank_756 (by omega) (by omega)
        · by_cases h4 : k < 792
          · by_cases h5 : k < 780
            · exact chunk k 768 12 bank_768 (by omega) (by omega)
            · exact chunk k 780 12 bank_780 (by omega) (by omega)
          · by_cases h5 : k < 804
            · exact chunk k 792 12 bank_792 (by omega) (by omega)
            · by_cases h6 : k < 816
              · exact chunk k 804 12 bank_804 (by omega) (by omega)
              · exact chunk k 816 1 bank_816 (by omega) (by omega)

abbrev simplex_0 := weights_0
theorem good_root_0 : Good simplex_0 := (terminal _ _ bank_valid leaf_0)

abbrev simplex_1 := weights_1
theorem good_root_1 : Good simplex_1 := (terminal _ _ bank_valid leaf_1)

abbrev simplex_2 := weights_2
theorem good_root_2 : Good simplex_2 := (terminal _ _ bank_valid leaf_2)

abbrev simplex_3 := weights_3
theorem good_root_3 : Good simplex_3 := (terminal _ _ bank_valid leaf_3)

def cell_0 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 227118045798773620236288, 227559901279862868959232, 454232626077633953710080, 453348915115442596528128, 152296896667998664802336, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_0 : Good cell_0 :=
  glue cell_0 weights_4 weights_5 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_4) (terminal _ _ bank_valid leaf_5)

abbrev simplex_4 := cell_0
theorem good_root_4 : Good simplex_4 := good_0

abbrev simplex_5 := weights_6
theorem good_root_5 : Good simplex_5 := (terminal _ _ bank_valid leaf_6)

abbrev simplex_6 := weights_7
theorem good_root_6 : Good simplex_6 := (terminal _ _ bank_valid leaf_7)

abbrev simplex_7 := weights_8
theorem good_root_7 : Good simplex_7 := (terminal _ _ bank_valid leaf_8)

abbrev simplex_8 := weights_9
theorem good_root_8 : Good simplex_8 := (terminal _ _ bank_valid leaf_9)

abbrev simplex_9 := weights_10
theorem good_root_9 : Good simplex_9 := (terminal _ _ bank_valid leaf_10)

def cell_1 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 227118045798773620236288, 454232626077633953710080, 227559901276564334100480, 453348915115442596528128, 454232626077621093974016, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_1 : Good cell_1 :=
  glue cell_1 weights_11 weights_12 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_11) (terminal _ _ bank_valid leaf_12)

abbrev simplex_10 := cell_1
theorem good_root_10 : Good simplex_10 := good_1

def cell_2 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 227118045798773620236288, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 152296896667998664802336, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_2 : Good cell_2 :=
  glue cell_2 weights_13 weights_14 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_13) (terminal _ _ bank_valid leaf_14)

abbrev simplex_11 := cell_2
theorem good_root_11 : Good simplex_11 := good_2

def cell_3 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 227118045798773620236288, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 151413183454020370448416, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_3 : Good cell_3 :=
  glue cell_3 weights_15 weights_16 4 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_15) (terminal _ _ bank_valid leaf_16)

abbrev simplex_12 := cell_3
theorem good_root_12 : Good simplex_12 := good_3

abbrev simplex_13 := weights_17
theorem good_root_13 : Good simplex_13 := (terminal _ _ bank_valid leaf_17)

def cell_4 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 227559901279862868959232, 454232626077633953710080, 885447099847733723136, 453348915115442596528128, 454232626077621093974016, 152296896667998664802336, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_4 : Good cell_4 :=
  glue cell_4 weights_18 weights_19 5 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_18) (terminal _ _ bank_valid leaf_19)

abbrev simplex_14 := cell_4
theorem good_root_14 : Good simplex_14 := good_4

abbrev simplex_15 := weights_20
theorem good_root_15 : Good simplex_15 := (terminal _ _ bank_valid leaf_20)

abbrev simplex_16 := weights_21
theorem good_root_16 : Good simplex_16 := (terminal _ _ bank_valid leaf_21)

def cell_5 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 227559901279862868959232, 454232626077633953710080, 453348915115442596528128, 454232626077621093974016, 152296896667998664802336, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_5 : Good cell_5 :=
  glue cell_5 weights_22 weights_23 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_22) (terminal _ _ bank_valid leaf_23)

abbrev simplex_17 := cell_5
theorem good_root_17 : Good simplex_17 := good_5

abbrev simplex_18 := weights_24
theorem good_root_18 : Good simplex_18 := (terminal _ _ bank_valid leaf_24)

def cell_6 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 453348915115442596528128, 454232626077621093974016, 152296896667998664802336, 227559901279856426508336, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_6 : Good cell_6 :=
  glue cell_6 weights_25 weights_26 4 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_25) (terminal _ _ bank_valid leaf_26)

abbrev simplex_19 := cell_6
theorem good_root_19 : Good simplex_19 := good_6

def cell_7 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 453348915115442596528128, 454232626077621093974016, 227559901279856426508336, 227117181107638722674736, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_7 : Good cell_7 :=
  glue cell_7 weights_27 weights_28 4 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_27) (terminal _ _ bank_valid leaf_28)

abbrev simplex_20 := cell_7
theorem good_root_20 : Good simplex_20 := good_7

def cell_8 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 453348915115442596528128, 151413185705820167356448, 152296896667998664802336, 227559901279856426508336, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_8 : Good cell_8 :=
  glue cell_8 weights_29 weights_30 4 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_29) (terminal _ _ bank_valid leaf_30)

abbrev simplex_21 := cell_8
theorem good_root_21 : Good simplex_21 := good_8

abbrev simplex_22 := weights_31
theorem good_root_22 : Good simplex_22 := (terminal _ _ bank_valid leaf_31)

def cell_9 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 453348915115442596528128, 151413185705820167356448, 227118045798767177785392, 227559901279856426508336, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_9 : Good cell_9 :=
  glue cell_9 weights_32 weights_33 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_32) (terminal _ _ bank_valid leaf_33)

abbrev simplex_23 := cell_9
theorem good_root_23 : Good simplex_23 := good_9

abbrev simplex_24 := weights_34
theorem good_root_24 : Good simplex_24 := (terminal _ _ bank_valid leaf_34)

def cell_10 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 453348915115442596528128, 227118045798767177785392, 227559901279856426508336, 227117181107638722674736, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_10 : Good cell_10 :=
  glue cell_10 weights_35 weights_36 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_35) (terminal _ _ bank_valid leaf_36)

abbrev simplex_25 := cell_10
theorem good_root_25 : Good simplex_25 := good_10

abbrev simplex_26 := weights_37
theorem good_root_26 : Good simplex_26 := (terminal _ _ bank_valid leaf_37)

def cell_11 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 454232626077621093974016, 152296896667998664802336, 152296896663600618324000, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_11 : Good cell_11 :=
  glue cell_11 weights_38 weights_39 3 2 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_38) (terminal _ _ bank_valid leaf_39)

abbrev simplex_27 := cell_11
theorem good_root_27 : Good simplex_27 := good_11

def cell_12 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 454232626077621093974016, 152296896667998664802336, 227117179422087409852464, 227117181107638722674736, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_12 : Good cell_12 :=
  glue cell_12 weights_40 weights_41 6 2 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_40) (terminal _ _ bank_valid leaf_41)

abbrev simplex_28 := cell_12
theorem good_root_28 : Good simplex_28 := good_12

def cell_13 : Array ℕ := #[453348915115455481380864, 226675323941011046006784, 454232626077633953710080, 885447099847733723136, 454232626077627523842048, 152296896667998664802336, 227117179422087409852464, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_13 : Good cell_13 :=
  glue cell_13 weights_42 weights_43 3 2 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_42) (terminal _ _ bank_valid leaf_43)

def cell_14 : Array ℕ := #[453348915115455481380864, 226675323941011046006784, 454232626077633953710080, 885447099847733723136, 454232626077621093974016, 152296896667998664802336, 227117179422087409852464, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_14 : Good cell_14 :=
  glue cell_14 cell_13 weights_44 4 2 (by decide) (by decide +kernel)
    (by decide +kernel) good_13 (terminal _ _ bank_valid leaf_44)

def cell_15 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 454232626077621093974016, 152296896667998664802336, 227117179422087409852464, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_15 : Good cell_15 :=
  glue cell_15 cell_14 weights_45 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_14 (terminal _ _ bank_valid leaf_45)

abbrev simplex_29 := cell_15
theorem good_root_29 : Good simplex_29 := good_15

abbrev simplex_30 := weights_46
theorem good_root_30 : Good simplex_30 := (terminal _ _ bank_valid leaf_46)

def cell_16 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 227559901279856426508336, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_16 : Good cell_16 :=
  glue cell_16 weights_47 weights_48 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_47) (terminal _ _ bank_valid leaf_48)

abbrev simplex_31 := cell_16
theorem good_root_31 : Good simplex_31 := good_16

def cell_17 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 887173104392063680608, 227118044109923747389536, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_17 : Good cell_17 :=
  glue cell_17 weights_49 weights_50 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_49) (terminal _ _ bank_valid leaf_50)

abbrev simplex_32 := cell_17
theorem good_root_32 : Good simplex_32 := good_17

def cell_18 : Array ℕ := #[453348915115455481380864, 340012119528233263693824, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 227117181107638722674736, 887173104392063680608, 453348915115449026371632]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_18 : Good cell_18 :=
  glue cell_18 weights_51 weights_52 3 2 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_51) (terminal _ _ bank_valid leaf_52)

def cell_19 : Array ℕ := #[453348915115455481380864, 226675323941011046006784, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 227117181107638722674736, 887173104392063680608, 453348915115449026371632]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_19 : Good cell_19 :=
  glue cell_19 cell_18 weights_53 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_18 (terminal _ _ bank_valid leaf_53)

def cell_20 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 227117181107638722674736, 887173104392063680608, 453348915115449026371632]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_20 : Good cell_20 :=
  glue cell_20 cell_19 weights_54 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_19 (terminal _ _ bank_valid leaf_54)

def cell_21 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 227117181107638722674736, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_21 : Good cell_21 :=
  glue cell_21 cell_20 weights_55 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_20 (terminal _ _ bank_valid leaf_55)

abbrev simplex_33 := cell_21
theorem good_root_33 : Good simplex_33 := good_21

def cell_22 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 887173104392063680608, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_22 : Good cell_22 :=
  glue cell_22 weights_56 weights_57 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_56) (terminal _ _ bank_valid leaf_57)

def cell_23 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_23 : Good cell_23 :=
  glue cell_23 cell_22 weights_58 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_22 (terminal _ _ bank_valid leaf_58)

abbrev simplex_34 := cell_23
theorem good_root_34 : Good simplex_34 := good_23

abbrev simplex_35 := weights_59
theorem good_root_35 : Good simplex_35 := (terminal _ _ bank_valid leaf_59)

def cell_24 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227559901279856426508336, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_24 : Good cell_24 :=
  glue cell_24 weights_60 weights_61 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_60) (terminal _ _ bank_valid leaf_61)

abbrev simplex_36 := cell_24
theorem good_root_36 : Good simplex_36 := good_24

def cell_25 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227117181107638722674736, 887173104392063680608, 453348915115449026371632]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_25 : Good cell_25 :=
  glue cell_25 weights_62 weights_63 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_62) (terminal _ _ bank_valid leaf_63)

def cell_26 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227117181107638722674736, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_26 : Good cell_26 :=
  glue cell_26 cell_25 weights_64 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_25 (terminal _ _ bank_valid leaf_64)

abbrev simplex_37 := cell_26
theorem good_root_37 : Good simplex_37 := good_26

def cell_27 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 887173104392063680608, 151413183454020353671264, 227118044109923747389536, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_27 : Good cell_27 :=
  glue cell_27 weights_65 weights_66 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_65) (terminal _ _ bank_valid leaf_66)

abbrev simplex_38 := cell_27
theorem good_root_38 : Good simplex_38 := good_27

def cell_28 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 887173104392063680608, 151413183454020353671264, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_28 : Good cell_28 :=
  glue cell_28 weights_67 weights_68 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_67) (terminal _ _ bank_valid leaf_68)

abbrev simplex_39 := cell_28
theorem good_root_39 : Good simplex_39 := good_28

def cell_29 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 151706600857648549085216, 151706600857639975927840, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_29 : Good cell_29 :=
  glue cell_29 weights_69 weights_70 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_69) (terminal _ _ bank_valid leaf_70)

abbrev simplex_40 := cell_29
theorem good_root_40 : Good simplex_40 := good_29

abbrev simplex_41 := weights_71
theorem good_root_41 : Good simplex_41 := (terminal _ _ bank_valid leaf_71)

def cell_30 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 151706600857648549085216, 887173104392063680608, 227118044109923747389536, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_30 : Good cell_30 :=
  glue cell_30 weights_72 weights_73 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_72) (terminal _ _ bank_valid leaf_73)

abbrev simplex_42 := cell_30
theorem good_root_42 : Good simplex_42 := good_30

def cell_31 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 151706600857639975927840, 227117179422087409852464, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_31 : Good cell_31 :=
  glue cell_31 weights_74 weights_75 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_74) (terminal _ _ bank_valid leaf_75)

abbrev simplex_43 := cell_31
theorem good_root_43 : Good simplex_43 := good_31

abbrev simplex_44 := weights_76
theorem good_root_44 : Good simplex_44 := (terminal _ _ bank_valid leaf_76)

def cell_32 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 227117179422087409852464, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_32 : Good cell_32 :=
  glue cell_32 weights_77 weights_78 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_77) (terminal _ _ bank_valid leaf_78)

abbrev simplex_45 := cell_32
theorem good_root_45 : Good simplex_45 := good_32

abbrev simplex_46 := weights_79
theorem good_root_46 : Good simplex_46 := (terminal _ _ bank_valid leaf_79)

def cell_33 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 227118045798767177785392, 227559901279856426508336, 227117181107638722674736, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_33 : Good cell_33 :=
  glue cell_33 weights_80 weights_81 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_80) (terminal _ _ bank_valid leaf_81)

abbrev simplex_47 := cell_33
theorem good_root_47 : Good simplex_47 := good_33

def cell_34 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 885447099847733723136, 227559901279856426508336, 227117179422087409852464, 227117181107638722674736, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_34 : Good cell_34 :=
  glue cell_34 weights_82 weights_83 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_82) (terminal _ _ bank_valid leaf_83)

abbrev simplex_48 := cell_34
theorem good_root_48 : Good simplex_48 := good_34

def cell_35 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 454232626077621093974016, 152296896667998664802336, 227559901279856426508336, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_35 : Good cell_35 :=
  glue cell_35 weights_84 weights_85 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_84) (terminal _ _ bank_valid leaf_85)

abbrev simplex_49 := cell_35
theorem good_root_49 : Good simplex_49 := good_35

def cell_36 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 454232626077621093974016, 227559901279856426508336, 227117179422087409852464, 227117181107638722674736, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_36 : Good cell_36 :=
  glue cell_36 weights_86 weights_87 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_86) (terminal _ _ bank_valid leaf_87)

abbrev simplex_50 := cell_36
theorem good_root_50 : Good simplex_50 := good_36

def cell_37 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115449038954496, 454232626077621093974016, 227559901279856426508336, 227117179422087409852464, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_37 : Good cell_37 :=
  glue cell_37 weights_88 weights_89 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_88) (terminal _ _ bank_valid leaf_89)

def cell_38 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 454232626077621093974016, 227559901279856426508336, 227117179422087409852464, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_38 : Good cell_38 :=
  glue cell_38 cell_37 weights_90 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_37 (terminal _ _ bank_valid leaf_90)

abbrev simplex_51 := cell_38
theorem good_root_51 : Good simplex_51 := good_38

def cell_39 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 152296896667998664802336, 227559901279856426508336, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_39 : Good cell_39 :=
  glue cell_39 weights_91 weights_92 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_91) (terminal _ _ bank_valid leaf_92)

abbrev simplex_52 := cell_39
theorem good_root_52 : Good simplex_52 := good_39

def cell_40 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 151413183454020370448416, 887173104392063680608, 151413183454020353671264, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_40 : Good cell_40 :=
  glue cell_40 weights_93 weights_94 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_93) (terminal _ _ bank_valid leaf_94)

abbrev simplex_53 := cell_40
theorem good_root_53 : Good simplex_53 := good_40

abbrev simplex_54 := weights_95
theorem good_root_54 : Good simplex_54 := (terminal _ _ bank_valid leaf_95)

def cell_41 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 227118045798767177785392, 227559901279856426508336, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_41 : Good cell_41 :=
  glue cell_41 weights_96 weights_97 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_96) (terminal _ _ bank_valid leaf_97)

abbrev simplex_55 := cell_41
theorem good_root_55 : Good simplex_55 := good_41

def cell_42 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 227117179422087409852464, 227117181107638722674736, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_42 : Good cell_42 :=
  glue cell_42 weights_98 weights_99 8 7 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_98) (terminal _ _ bank_valid leaf_99)

abbrev simplex_56 := cell_42
theorem good_root_56 : Good simplex_56 := good_42

def cell_43 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115449038954496, 151413185705820167356448, 227117179422087409852464, 887173104392063680608, 114002611135481659834464, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_43 : Good cell_43 :=
  glue cell_43 weights_102 weights_103 8 7 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_102) (terminal _ _ bank_valid leaf_103)

def cell_44 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115449038954496, 151413185705820167356448, 227117179422087409852464, 887173104392063680608, 227118045795468630343776, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_44 : Good cell_44 :=
  glue cell_44 weights_101 cell_43 8 7 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_101) good_43

def cell_45 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 227117179422087409852464, 887173104392063680608, 227118045795468630343776, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_45 : Good cell_45 :=
  glue cell_45 cell_44 weights_104 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_44 (terminal _ _ bank_valid leaf_104)

def cell_46 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 227117179422087409852464, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_46 : Good cell_46 :=
  glue cell_46 weights_100 cell_45 8 7 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_100) good_45

abbrev simplex_57 := cell_46
theorem good_root_57 : Good simplex_57 := good_46

def cell_47 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115449038954496, 151413185705820167356448, 887173104392063680608, 151413183454020353671264, 227118045795468630343776, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_47 : Good cell_47 :=
  glue cell_47 weights_106 weights_107 8 7 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_106) (terminal _ _ bank_valid leaf_107)

def cell_48 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 887173104392063680608, 151413183454020353671264, 227118045795468630343776, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_48 : Good cell_48 :=
  glue cell_48 cell_47 weights_108 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_47 (terminal _ _ bank_valid leaf_108)

def cell_49 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 151413185705820167356448, 887173104392063680608, 151413183454020353671264, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_49 : Good cell_49 :=
  glue cell_49 weights_105 cell_48 8 7 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_105) good_48

abbrev simplex_58 := cell_49
theorem good_root_58 : Good simplex_58 := good_49

def cell_50 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 227118045798767177785392, 227559901279856426508336, 227117179422087409852464, 227117181107638722674736, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_50 : Good cell_50 :=
  glue cell_50 weights_109 weights_110 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_109) (terminal _ _ bank_valid leaf_110)

abbrev simplex_59 := cell_50
theorem good_root_59 : Good simplex_59 := good_50

def cell_51 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 453348915115442596528128, 227118045798767177785392, 227559901279856426508336, 227117179422087409852464, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_51 : Good cell_51 :=
  glue cell_51 weights_111 weights_112 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_111) (terminal _ _ bank_valid leaf_112)

abbrev simplex_60 := cell_51
theorem good_root_60 : Good simplex_60 := good_51

def cell_52 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 454232626077621093974016, 152296896667998664802336, 227559901279856426508336, 227117179422087409852464, 227117181107638722674736, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_52 : Good cell_52 :=
  glue cell_52 weights_113 weights_114 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_113) (terminal _ _ bank_valid leaf_114)

abbrev simplex_61 := cell_52
theorem good_root_61 : Good simplex_61 := good_52

def cell_53 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 454232626077633953710080, 454232626077621093974016, 152296896667998664802336, 227559901279856426508336, 227117179422087409852464, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_53 : Good cell_53 :=
  glue cell_53 weights_115 weights_116 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_115) (terminal _ _ bank_valid leaf_116)

abbrev simplex_62 := cell_53
theorem good_root_62 : Good simplex_62 := good_53

abbrev simplex_63 := weights_117
theorem good_root_63 : Good simplex_63 := (terminal _ _ bank_valid leaf_117)

abbrev simplex_64 := weights_118
theorem good_root_64 : Good simplex_64 := (terminal _ _ bank_valid leaf_118)

abbrev simplex_65 := weights_119
theorem good_root_65 : Good simplex_65 := (terminal _ _ bank_valid leaf_119)

abbrev simplex_66 := weights_120
theorem good_root_66 : Good simplex_66 := (terminal _ _ bank_valid leaf_120)

def cell_54 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 227559901279856426508336, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_54 : Good cell_54 :=
  glue cell_54 weights_121 weights_122 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_121) (terminal _ _ bank_valid leaf_122)

abbrev simplex_67 := cell_54
theorem good_root_67 : Good simplex_67 := good_54

def cell_55 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 454232626077621093924960, 887173104392063680608, 227118044109923747389536, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_55 : Good cell_55 :=
  glue cell_55 weights_123 weights_124 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_123) (terminal _ _ bank_valid leaf_124)

abbrev simplex_68 := cell_55
theorem good_root_68 : Good simplex_68 := good_55

def cell_56 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 151412032784324150444064, 151412032784315560542240, 453348915115455456215136, 454232626077621093924960, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_56 : Good cell_56 :=
  glue cell_56 weights_125 weights_126 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_125) (terminal _ _ bank_valid leaf_126)

abbrev simplex_69 := cell_56
theorem good_root_69 : Good simplex_69 := good_56

abbrev simplex_70 := weights_127
theorem good_root_70 : Good simplex_70 := (terminal _ _ bank_valid leaf_127)

def cell_57 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 151412032784324150444064, 453348915115455456215136, 227559901276564334051424, 454232626077621093924960, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_57 : Good cell_57 :=
  glue cell_57 weights_128 weights_129 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_128) (terminal _ _ bank_valid leaf_129)

abbrev simplex_71 := cell_57
theorem good_root_71 : Good simplex_71 := good_57

def cell_58 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 227117181107638722674736, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_58 : Good cell_58 :=
  glue cell_58 weights_130 weights_131 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_130) (terminal _ _ bank_valid leaf_131)

abbrev simplex_72 := cell_58
theorem good_root_72 : Good simplex_72 := good_58

def cell_59 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 453348915115455456215136, 454232626077621093924960, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_59 : Good cell_59 :=
  glue cell_59 weights_132 weights_133 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_132) (terminal _ _ bank_valid leaf_133)

def cell_60 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 453348915115455456215136, 454232626077621093924960, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_60 : Good cell_60 :=
  glue cell_60 cell_59 weights_134 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_59 (terminal _ _ bank_valid leaf_134)

abbrev simplex_73 := cell_60
theorem good_root_73 : Good simplex_73 := good_60

def cell_61 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_61 : Good cell_61 :=
  glue cell_61 weights_135 weights_136 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_135) (terminal _ _ bank_valid leaf_136)

abbrev simplex_74 := cell_61
theorem good_root_74 : Good simplex_74 := good_61

abbrev simplex_75 := weights_137
theorem good_root_75 : Good simplex_75 := (terminal _ _ bank_valid leaf_137)

abbrev simplex_76 := weights_138
theorem good_root_76 : Good simplex_76 := (terminal _ _ bank_valid leaf_138)

def cell_62 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 227118045798773620211760, 453348915115455456215136, 454232626077633953661024, 454232626077621093924960, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_62 : Good cell_62 :=
  glue cell_62 weights_139 weights_140 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_139) (terminal _ _ bank_valid leaf_140)

abbrev simplex_77 := cell_62
theorem good_root_77 : Good simplex_77 := good_62

abbrev simplex_78 := weights_141
theorem good_root_78 : Good simplex_78 := (terminal _ _ bank_valid leaf_141)

abbrev simplex_79 := weights_142
theorem good_root_79 : Good simplex_79 := (terminal _ _ bank_valid leaf_142)

def cell_63 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 227118045798773607653424, 453348915115455456215136, 454232626077633953661024, 454232626077621093924960, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_63 : Good cell_63 :=
  glue cell_63 weights_143 weights_144 5 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_143) (terminal _ _ bank_valid leaf_144)

abbrev simplex_80 := cell_63
theorem good_root_80 : Good simplex_80 := good_63

abbrev simplex_81 := weights_145
theorem good_root_81 : Good simplex_81 := (terminal _ _ bank_valid leaf_145)

def cell_64 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227559901279856426508336, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_64 : Good cell_64 :=
  glue cell_64 weights_146 weights_147 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_146) (terminal _ _ bank_valid leaf_147)

abbrev simplex_82 := cell_64
theorem good_root_82 : Good simplex_82 := good_64

def cell_65 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227117181107638722674736, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_65 : Good cell_65 :=
  glue cell_65 weights_148 weights_149 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_148) (terminal _ _ bank_valid leaf_149)

abbrev simplex_83 := cell_65
theorem good_root_83 : Good simplex_83 := good_65

def cell_66 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 453348915115455456215136, 454232626077621093924960, 227118044109923747389536, 114002611135481659834464, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_66 : Good cell_66 :=
  glue cell_66 weights_152 weights_153 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_152) (terminal _ _ bank_valid leaf_153)

def cell_67 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 453348915115455456215136, 454232626077621093924960, 227118044109923747389536, 227118045795468630343776, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_67 : Good cell_67 :=
  glue cell_67 weights_151 cell_66 8 7 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_151) good_66

def cell_68 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 453348915115455456215136, 454232626077621093924960, 227118044109923747389536, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_68 : Good cell_68 :=
  glue cell_68 weights_150 cell_67 8 7 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_150) good_67

abbrev simplex_84 := cell_68
theorem good_root_84 : Good simplex_84 := good_68

def cell_69 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 454232626077621093924960, 887173104392063680608, 151413183454020353671264, 227118044109923747389536, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_69 : Good cell_69 :=
  glue cell_69 weights_154 weights_155 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_154) (terminal _ _ bank_valid leaf_155)

abbrev simplex_85 := cell_69
theorem good_root_85 : Good simplex_85 := good_69

def cell_70 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 151413185705820167356448, 454232626077621093924960, 887173104392063680608, 151413183454020353671264, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_70 : Good cell_70 :=
  glue cell_70 weights_156 weights_157 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_156) (terminal _ _ bank_valid leaf_157)

abbrev simplex_86 := cell_70
theorem good_root_86 : Good simplex_86 := good_70

def cell_71 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 152296896667998664802336, 151706600857648549085216, 151706600857639975927840, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_71 : Good cell_71 :=
  glue cell_71 weights_158 weights_159 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_158) (terminal _ _ bank_valid leaf_159)

abbrev simplex_87 := cell_71
theorem good_root_87 : Good simplex_87 := good_71

abbrev simplex_88 := weights_160
theorem good_root_88 : Good simplex_88 := (terminal _ _ bank_valid leaf_160)

abbrev simplex_89 := weights_161
theorem good_root_89 : Good simplex_89 := (terminal _ _ bank_valid leaf_161)

abbrev simplex_90 := weights_162
theorem good_root_90 : Good simplex_90 := (terminal _ _ bank_valid leaf_162)

def cell_72 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 152296896667998664802336, 151706600857648549085216, 454232626077621093924960, 887173104392063680608, 227118044109923747389536, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_72 : Good cell_72 :=
  glue cell_72 weights_163 weights_164 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_163) (terminal _ _ bank_valid leaf_164)

abbrev simplex_91 := cell_72
theorem good_root_91 : Good simplex_91 := good_72

def cell_73 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 152296896667998664802336, 151706600857639975927840, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_73 : Good cell_73 :=
  glue cell_73 weights_165 weights_166 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_165) (terminal _ _ bank_valid leaf_166)

abbrev simplex_92 := cell_73
theorem good_root_92 : Good simplex_92 := good_73

abbrev simplex_93 := weights_167
theorem good_root_93 : Good simplex_93 := (terminal _ _ bank_valid leaf_167)

abbrev simplex_94 := weights_168
theorem good_root_94 : Good simplex_94 := (terminal _ _ bank_valid leaf_168)

abbrev simplex_95 := weights_169
theorem good_root_95 : Good simplex_95 := (terminal _ _ bank_valid leaf_169)

def cell_74 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 152296896667998664802336, 227559901279862856376368, 454232626077627523792992, 454232626077621093924960, 227118044109923747389536, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_74 : Good cell_74 :=
  glue cell_74 weights_171 weights_172 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_171) (terminal _ _ bank_valid leaf_172)

def cell_75 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 152296896667998664802336, 227559901279862856376368, 454232626077633953661024, 454232626077621093924960, 227118044109923747389536, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_75 : Good cell_75 :=
  glue cell_75 weights_170 cell_74 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_170) good_74

abbrev simplex_96 := cell_75
theorem good_root_96 : Good simplex_96 := good_75

def cell_76 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_76 : Good cell_76 :=
  glue cell_76 weights_173 weights_174 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_173) (terminal _ _ bank_valid leaf_174)

abbrev simplex_97 := cell_76
theorem good_root_97 : Good simplex_97 := good_76

abbrev simplex_98 := weights_175
theorem good_root_98 : Good simplex_98 := (terminal _ _ bank_valid leaf_175)

def cell_77 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 227559899591006578802784, 152296896663600618291296, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_77 : Good cell_77 :=
  glue cell_77 weights_176 weights_177 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_176) (terminal _ _ bank_valid leaf_177)

def cell_78 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 152296896663600618291296, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_78 : Good cell_78 :=
  glue cell_78 cell_77 weights_178 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) good_77 (terminal _ _ bank_valid leaf_178)

abbrev simplex_99 := cell_78
theorem good_root_99 : Good simplex_99 := good_78

def cell_79 : Array ℕ := #[453348915115455481380864, 226675323941011046006784, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 227118044109923747389536, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_79 : Good cell_79 :=
  glue cell_79 weights_179 weights_180 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_179) (terminal _ _ bank_valid leaf_180)

def cell_80 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 227118044109923747389536, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_80 : Good cell_80 :=
  glue cell_80 cell_79 weights_181 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_79 (terminal _ _ bank_valid leaf_181)

abbrev simplex_100 := cell_80
theorem good_root_100 : Good simplex_100 := good_80

abbrev simplex_101 := weights_182
theorem good_root_101 : Good simplex_101 := (terminal _ _ bank_valid leaf_182)

abbrev simplex_102 := weights_183
theorem good_root_102 : Good simplex_102 := (terminal _ _ bank_valid leaf_183)

abbrev simplex_103 := weights_184
theorem good_root_103 : Good simplex_103 := (terminal _ _ bank_valid leaf_184)

def cell_81 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 227118045798773620211760, 453348915115455456215136, 454232626077633953661024, 227559901276564334051424, 454232626077621093924960, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_81 : Good cell_81 :=
  glue cell_81 weights_185 weights_186 4 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_185) (terminal _ _ bank_valid leaf_186)

abbrev simplex_104 := cell_81
theorem good_root_104 : Good simplex_104 := good_81

abbrev simplex_105 := weights_187
theorem good_root_105 : Good simplex_105 := (terminal _ _ bank_valid leaf_187)

abbrev simplex_106 := weights_188
theorem good_root_106 : Good simplex_106 := (terminal _ _ bank_valid leaf_188)

def cell_82 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 227118045798773607653424, 227559901279862856376368, 454232626077633953661024, 454232626077621093924960, 227118044109923747389536, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_82 : Good cell_82 :=
  glue cell_82 weights_189 weights_190 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_189) (terminal _ _ bank_valid leaf_190)

abbrev simplex_107 := cell_82
theorem good_root_107 : Good simplex_107 := good_82

abbrev simplex_108 := weights_191
theorem good_root_108 : Good simplex_108 := (terminal _ _ bank_valid leaf_191)

def cell_83 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 227118045798773607653424, 453348915115455468798000, 454232626077633953661024, 454232626077621093924960, 227118044109923747389536, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_83 : Good cell_83 :=
  glue cell_83 weights_192 weights_193 1 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_192) (terminal _ _ bank_valid leaf_193)

def cell_84 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 227118045798773607653424, 453348915115455456215136, 454232626077633953661024, 454232626077621093924960, 227118044109923747389536, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_84 : Good cell_84 :=
  glue cell_84 cell_83 weights_194 4 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_83 (terminal _ _ bank_valid leaf_194)

abbrev simplex_109 := cell_84
theorem good_root_109 : Good simplex_109 := good_84

def cell_85 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 227118045798767177785392, 227559901279856426508336, 227117181107638722674736, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_85 : Good cell_85 :=
  glue cell_85 weights_195 weights_196 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_195) (terminal _ _ bank_valid leaf_196)

abbrev simplex_110 := cell_85
theorem good_root_110 : Good simplex_110 := good_85

def cell_86 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 885447099847733723136, 227559901279856426508336, 227117179422087409852464, 227117181107638722674736, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_86 : Good cell_86 :=
  glue cell_86 weights_197 weights_198 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_197) (terminal _ _ bank_valid leaf_198)

abbrev simplex_111 := cell_86
theorem good_root_111 : Good simplex_111 := good_86

abbrev simplex_112 := weights_199
theorem good_root_112 : Good simplex_112 := (terminal _ _ bank_valid leaf_199)

abbrev simplex_113 := weights_200
theorem good_root_113 : Good simplex_113 := (terminal _ _ bank_valid leaf_200)

abbrev simplex_114 := weights_201
theorem good_root_114 : Good simplex_114 := (terminal _ _ bank_valid leaf_201)

abbrev simplex_115 := weights_202
theorem good_root_115 : Good simplex_115 := (terminal _ _ bank_valid leaf_202)

abbrev simplex_116 := weights_203
theorem good_root_116 : Good simplex_116 := (terminal _ _ bank_valid leaf_203)

def cell_87 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 151413185705820167356448, 227118045798773607653424, 453348915115455456215136, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_87 : Good cell_87 :=
  glue cell_87 weights_204 weights_205 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_204) (terminal _ _ bank_valid leaf_205)

abbrev simplex_117 := cell_87
theorem good_root_117 : Good simplex_117 := good_87

abbrev simplex_118 := weights_206
theorem good_root_118 : Good simplex_118 := (terminal _ _ bank_valid leaf_206)

abbrev simplex_119 := weights_207
theorem good_root_119 : Good simplex_119 := (terminal _ _ bank_valid leaf_207)

abbrev simplex_120 := weights_208
theorem good_root_120 : Good simplex_120 := (terminal _ _ bank_valid leaf_208)

abbrev simplex_121 := weights_209
theorem good_root_121 : Good simplex_121 := (terminal _ _ bank_valid leaf_209)

abbrev simplex_122 := weights_210
theorem good_root_122 : Good simplex_122 := (terminal _ _ bank_valid leaf_210)

abbrev simplex_123 := weights_211
theorem good_root_123 : Good simplex_123 := (terminal _ _ bank_valid leaf_211)

abbrev simplex_124 := weights_212
theorem good_root_124 : Good simplex_124 := (terminal _ _ bank_valid leaf_212)

abbrev simplex_125 := weights_213
theorem good_root_125 : Good simplex_125 := (terminal _ _ bank_valid leaf_213)

def cell_88 : Array ℕ := #[453348915115455481380864, 1732766566610632704, 227118045798773607653424, 453348915115455456215136, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 227118044109923747389536, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_88 : Good cell_88 :=
  glue cell_88 weights_214 weights_215 3 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_214) (terminal _ _ bank_valid leaf_215)

abbrev simplex_126 := cell_88
theorem good_root_126 : Good simplex_126 := good_88

abbrev simplex_127 := weights_216
theorem good_root_127 : Good simplex_127 := (terminal _ _ bank_valid leaf_216)

abbrev simplex_128 := weights_217
theorem good_root_128 : Good simplex_128 := (terminal _ _ bank_valid leaf_217)

def cell_89 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 454232626077621093974016, 152296896667998664802336, 152296896663600618324000, 887173104392063680608, 152296896663600618291296, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_89 : Good cell_89 :=
  glue cell_89 weights_218 weights_219 3 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_218) (terminal _ _ bank_valid leaf_219)

abbrev simplex_129 := cell_89
theorem good_root_129 : Good simplex_129 := good_89

abbrev simplex_130 := weights_220
theorem good_root_130 : Good simplex_130 := (terminal _ _ bank_valid leaf_220)

def cell_90 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 340895831333187398713344, 454232626077621093974016, 152296896667998664802336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_90 : Good cell_90 :=
  glue cell_90 weights_221 weights_222 7 6 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_221) (terminal _ _ bank_valid leaf_222)

def cell_91 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 227559036588740843716608, 454232626077621093974016, 152296896667998664802336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_91 : Good cell_91 :=
  glue cell_91 cell_90 weights_223 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) good_90 (terminal _ _ bank_valid leaf_223)

def cell_92 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 454232626077621093974016, 152296896667998664802336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_92 : Good cell_92 :=
  glue cell_92 cell_91 weights_224 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) good_91 (terminal _ _ bank_valid leaf_224)

abbrev simplex_131 := cell_92
theorem good_root_131 : Good simplex_131 := good_92

def cell_93 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 454232626077621093974016, 152296896667998664802336, 454232626077627523817520, 887173104392063680608, 152296896663600618291296, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_93 : Good cell_93 :=
  glue cell_93 weights_225 weights_226 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_225) (terminal _ _ bank_valid leaf_226)

def cell_94 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 454232626077621093974016, 152296896667998664802336, 454232626077621093924960, 887173104392063680608, 152296896663600618291296, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_94 : Good cell_94 :=
  glue cell_94 cell_93 weights_227 5 1 (by decide) (by decide +kernel)
    (by decide +kernel) good_93 (terminal _ _ bank_valid leaf_227)

abbrev simplex_132 := cell_94
theorem good_root_132 : Good simplex_132 := good_94

abbrev simplex_133 := weights_228
theorem good_root_133 : Good simplex_133 := (terminal _ _ bank_valid leaf_228)

def cell_95 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 227559901279856426508336, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_95 : Good cell_95 :=
  glue cell_95 weights_229 weights_230 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_229) (terminal _ _ bank_valid leaf_230)

abbrev simplex_134 := cell_95
theorem good_root_134 : Good simplex_134 := good_95

def cell_96 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 887173104392063680608, 227118044109923747389536, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_96 : Good cell_96 :=
  glue cell_96 weights_231 weights_232 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_231) (terminal _ _ bank_valid leaf_232)

abbrev simplex_135 := cell_96
theorem good_root_135 : Good simplex_135 := good_96

def cell_97 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 227117181107638722674736, 887173104392063680608, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_97 : Good cell_97 :=
  glue cell_97 weights_233 weights_234 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_233) (terminal _ _ bank_valid leaf_234)

def cell_98 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 227117181107638722674736, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_98 : Good cell_98 :=
  glue cell_98 cell_97 weights_235 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_97 (terminal _ _ bank_valid leaf_235)

abbrev simplex_136 := cell_98
theorem good_root_136 : Good simplex_136 := good_98

abbrev simplex_137 := weights_236
theorem good_root_137 : Good simplex_137 := (terminal _ _ bank_valid leaf_236)

def cell_99 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227559901279856426508336, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_99 : Good cell_99 :=
  glue cell_99 weights_237 weights_238 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_237) (terminal _ _ bank_valid leaf_238)

abbrev simplex_138 := cell_99
theorem good_root_138 : Good simplex_138 := good_99

def cell_100 : Array ℕ := #[453348915115452253876248, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227117181107638722674736, 887173104392063680608, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_100 : Good cell_100 :=
  glue cell_100 weights_240 weights_241 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_240) (terminal _ _ bank_valid leaf_241)

def cell_101 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227117181107638722674736, 887173104392063680608, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_101 : Good cell_101 :=
  glue cell_101 weights_239 cell_100 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_239) good_100

def cell_102 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227117181107638722674736, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_102 : Good cell_102 :=
  glue cell_102 cell_101 weights_242 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_101 (terminal _ _ bank_valid leaf_242)

abbrev simplex_139 := cell_102
theorem good_root_139 : Good simplex_139 := good_102

def cell_103 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 151413185705820167356448, 887173104392063680608, 151413183454020353671264, 227118044109923747389536, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_103 : Good cell_103 :=
  glue cell_103 weights_243 weights_244 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_243) (terminal _ _ bank_valid leaf_244)

abbrev simplex_140 := cell_103
theorem good_root_140 : Good simplex_140 := good_103

abbrev simplex_141 := weights_245
theorem good_root_141 : Good simplex_141 := (terminal _ _ bank_valid leaf_245)

def cell_104 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 151706600857648549085216, 227117179422100269588528, 454232626077633953661024, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_104 : Good cell_104 :=
  glue cell_104 weights_246 weights_247 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_246) (terminal _ _ bank_valid leaf_247)

abbrev simplex_142 := cell_104
theorem good_root_142 : Good simplex_142 := good_104

def cell_105 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 151706600857648549085216, 227117179422087409852464, 454232626077633953661024, 886310102119898701872, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_105 : Good cell_105 :=
  glue cell_105 weights_248 weights_249 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_248) (terminal _ _ bank_valid leaf_249)

def cell_106 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 886310102119898701872, 152296896667998664802336, 151706600857648549085216, 227117179422087409852464, 454232626077633953661024, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_106 : Good cell_106 :=
  glue cell_106 weights_250 weights_251 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_250) (terminal _ _ bank_valid leaf_251)

def cell_107 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 151706600857648549085216, 227117179422087409852464, 454232626077633953661024, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_107 : Good cell_107 :=
  glue cell_107 cell_105 cell_106 7 2 (by decide) (by decide +kernel)
    (by decide +kernel) good_105 good_106

abbrev simplex_143 := cell_107
theorem good_root_143 : Good simplex_143 := good_107

abbrev simplex_144 := weights_252
theorem good_root_144 : Good simplex_144 := (terminal _ _ bank_valid leaf_252)

def cell_108 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279862856376368, 227117179422100269588528, 454232626077633953661024, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_108 : Good cell_108 :=
  glue cell_108 weights_253 weights_254 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_253) (terminal _ _ bank_valid leaf_254)

abbrev simplex_145 := cell_108
theorem good_root_145 : Good simplex_145 := good_108

def cell_109 : Array ℕ := #[453348915115449026371632, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279862856376368, 454232626077633953661024, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_109 : Good cell_109 :=
  glue cell_109 weights_256 weights_257 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_256) (terminal _ _ bank_valid leaf_257)

def cell_110 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279862856376368, 454232626077633953661024, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_110 : Good cell_110 :=
  glue cell_110 weights_255 cell_109 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_255) good_109

abbrev simplex_146 := cell_110
theorem good_root_146 : Good simplex_146 := good_110

def cell_111 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 227559899591006578802784, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_111 : Good cell_111 :=
  glue cell_111 weights_258 weights_259 6 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_258) (terminal _ _ bank_valid leaf_259)

def cell_112 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 227117179422087409852464, 227559899591006578802784, 887173104392063680608, 453348915115449026371632]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_112 : Good cell_112 :=
  glue cell_112 weights_260 weights_261 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_260) (terminal _ _ bank_valid leaf_261)

def cell_113 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 227117179422087409852464, 227559899591006578802784, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_113 : Good cell_113 :=
  glue cell_113 cell_112 weights_262 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_112 (terminal _ _ bank_valid leaf_262)

def cell_114 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_114 : Good cell_114 :=
  glue cell_114 cell_111 cell_113 7 6 (by decide) (by decide +kernel)
    (by decide +kernel) good_111 good_113

abbrev simplex_147 := cell_114
theorem good_root_147 : Good simplex_147 := good_114

def cell_115 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 454232626077627523817520, 227559899591006578802784, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_115 : Good cell_115 :=
  glue cell_115 weights_263 weights_264 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_263) (terminal _ _ bank_valid leaf_264)

def cell_116 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 454232626077621093924960, 227559899591006578802784, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_116 : Good cell_116 :=
  glue cell_116 cell_115 weights_265 5 1 (by decide) (by decide +kernel)
    (by decide +kernel) good_115 (terminal _ _ bank_valid leaf_265)

def cell_117 : Array ℕ := #[453348915115455481380864, 227559036588740843716608, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 227559899591006578802784, 887173104392063680608, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_117 : Good cell_117 :=
  glue cell_117 weights_267 weights_268 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_267) (terminal _ _ bank_valid leaf_268)

def cell_118 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 227559899591006578802784, 887173104392063680608, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_118 : Good cell_118 :=
  glue cell_118 weights_266 cell_117 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_266) good_117

def cell_119 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 227559899591006578802784, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_119 : Good cell_119 :=
  glue cell_119 cell_118 weights_269 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_118 (terminal _ _ bank_valid leaf_269)

def cell_120 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227559901279856426508336, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_120 : Good cell_120 :=
  glue cell_120 cell_116 cell_119 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) good_116 good_119

abbrev simplex_148 := cell_120
theorem good_root_148 : Good simplex_148 := good_120

def cell_121 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227117179422087409852464, 454232626077633953661024, 454232626077627523817520, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_121 : Good cell_121 :=
  glue cell_121 weights_270 weights_271 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_270) (terminal _ _ bank_valid leaf_271)

def cell_122 : Array ℕ := #[453348915115455481380864, 454232626077627523817520, 885447099847733723136, 152296896667998664802336, 227117179422087409852464, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_122 : Good cell_122 :=
  glue cell_122 weights_272 weights_273 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_272) (terminal _ _ bank_valid leaf_273)

def cell_123 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 227117179422087409852464, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_123 : Good cell_123 :=
  glue cell_123 cell_121 cell_122 6 1 (by decide) (by decide +kernel)
    (by decide +kernel) good_121 good_122

abbrev simplex_149 := cell_123
theorem good_root_149 : Good simplex_149 := good_123

def cell_124 : Array ℕ := #[453348915115455481380864, 454232626077627523817520, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 152296896663600618291296, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_124 : Good cell_124 :=
  glue cell_124 weights_275 weights_276 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_275) (terminal _ _ bank_valid leaf_276)

def cell_125 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 152296896663600618291296, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_125 : Good cell_125 :=
  glue cell_125 weights_274 cell_124 5 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_274) good_124

abbrev simplex_150 := cell_125
theorem good_root_150 : Good simplex_150 := good_125

def cell_126 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 227559036588740843716608, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_126 : Good cell_126 :=
  glue cell_126 weights_277 weights_278 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_277) (terminal _ _ bank_valid leaf_278)

def cell_127 : Array ℕ := #[453348915115455481380864, 227559036588740843716608, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_127 : Good cell_127 :=
  glue cell_127 weights_279 weights_280 6 5 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_279) (terminal _ _ bank_valid leaf_280)

def cell_128 : Array ℕ := #[453348915115449026371632, 227559036588740843716608, 885447099847733723136, 152296896667998664802336, 454232626077627523792992, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_128 : Good cell_128 :=
  glue cell_128 weights_282 weights_283 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_282) (terminal _ _ bank_valid leaf_283)

def cell_129 : Array ℕ := #[453348915115449026371632, 227559036588740843716608, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_129 : Good cell_129 :=
  glue cell_129 weights_281 cell_128 5 4 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_281) good_128

def cell_130 : Array ℕ := #[453348915115455481380864, 227559036588740843716608, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_130 : Good cell_130 :=
  glue cell_130 cell_127 cell_129 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_127 good_129

def cell_131 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 152296896667998664802336, 454232626077633953661024, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_131 : Good cell_131 :=
  glue cell_131 cell_126 cell_130 2 1 (by decide) (by decide +kernel)
    (by decide +kernel) good_126 good_130

abbrev simplex_151 := cell_131
theorem good_root_151 : Good simplex_151 := good_131

abbrev simplex_152 := weights_284
theorem good_root_152 : Good simplex_152 := (terminal _ _ bank_valid leaf_284)

abbrev simplex_153 := weights_285
theorem good_root_153 : Good simplex_153 := (terminal _ _ bank_valid leaf_285)

abbrev simplex_154 := weights_286
theorem good_root_154 : Good simplex_154 := (terminal _ _ bank_valid leaf_286)

abbrev simplex_155 := weights_287
theorem good_root_155 : Good simplex_155 := (terminal _ _ bank_valid leaf_287)

def cell_132 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 227559901279862856376368, 227117179422100269588528, 454232626077633953661024, 887173104392063680608, 227118044109923747389536, 453348915115442571362400]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_132 : Good cell_132 :=
  glue cell_132 weights_288 weights_289 8 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_288) (terminal _ _ bank_valid leaf_289)

abbrev simplex_156 := cell_132
theorem good_root_156 : Good simplex_156 := good_132

def cell_133 : Array ℕ := #[453348915115449026371632, 454232626077633953710080, 885447099847733723136, 227559901279862856376368, 454232626077633953661024, 887173104392063680608, 227118044109923747389536, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_133 : Good cell_133 :=
  glue cell_133 weights_291 weights_292 2 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_291) (terminal _ _ bank_valid leaf_292)

def cell_134 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 227559901279862856376368, 454232626077633953661024, 887173104392063680608, 227118044109923747389536, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_134 : Good cell_134 :=
  glue cell_134 weights_290 cell_133 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_290) good_133

abbrev simplex_157 := cell_134
theorem good_root_157 : Good simplex_157 := good_134

def cell_135 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 227118045798767177785392, 227559901279856426508336, 227117181107638722674736, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_135 : Good cell_135 :=
  glue cell_135 weights_293 weights_294 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_293) (terminal _ _ bank_valid leaf_294)

abbrev simplex_158 := cell_135
theorem good_root_158 : Good simplex_158 := good_135

abbrev simplex_159 := weights_295
theorem good_root_159 : Good simplex_159 := (terminal _ _ bank_valid leaf_295)

def cell_136 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 886310102119898701872, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_136 : Good cell_136 :=
  glue cell_136 weights_296 weights_297 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_296) (terminal _ _ bank_valid leaf_297)

def cell_137 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 886310102119898701872, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 453348915115452253876248, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_137 : Good cell_137 :=
  glue cell_137 weights_298 weights_299 5 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_298) (terminal _ _ bank_valid leaf_299)

def cell_138 : Array ℕ := #[453348915115452253876248, 454232626077633953710080, 886310102119898701872, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_138 : Good cell_138 :=
  glue cell_138 weights_300 weights_301 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_300) (terminal _ _ bank_valid leaf_301)

def cell_139 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 886310102119898701872, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_139 : Good cell_139 :=
  glue cell_139 cell_137 cell_138 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_137 good_138

def cell_140 : Array ℕ := #[453348915115449026371632, 454232626077633953710080, 886310102119898701872, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_140 : Good cell_140 :=
  glue cell_140 weights_302 weights_303 5 1 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_302) (terminal _ _ bank_valid leaf_303)

def cell_141 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 886310102119898701872, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_141 : Good cell_141 :=
  glue cell_141 cell_139 cell_140 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_139 good_140

def cell_142 : Array ℕ := #[453348915115455481380864, 454232626077633953710080, 885447099847733723136, 227559901279856426508336, 227117179422087409852464, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_142 : Good cell_142 :=
  glue cell_142 cell_136 cell_141 6 2 (by decide) (by decide +kernel)
    (by decide +kernel) good_136 good_141

abbrev simplex_160 := cell_142
theorem good_root_160 : Good simplex_160 := good_142

abbrev simplex_161 := weights_304
theorem good_root_161 : Good simplex_161 := (terminal _ _ bank_valid leaf_304)

abbrev simplex_162 := weights_305
theorem good_root_162 : Good simplex_162 := (terminal _ _ bank_valid leaf_305)

abbrev simplex_163 := weights_306
theorem good_root_163 : Good simplex_163 := (terminal _ _ bank_valid leaf_306)

abbrev simplex_164 := weights_307
theorem good_root_164 : Good simplex_164 := (terminal _ _ bank_valid leaf_307)

abbrev simplex_165 := weights_308
theorem good_root_165 : Good simplex_165 := (terminal _ _ bank_valid leaf_308)

abbrev simplex_166 := weights_309
theorem good_root_166 : Good simplex_166 := (terminal _ _ bank_valid leaf_309)

abbrev simplex_167 := weights_310
theorem good_root_167 : Good simplex_167 := (terminal _ _ bank_valid leaf_310)

abbrev simplex_168 := weights_311
theorem good_root_168 : Good simplex_168 := (terminal _ _ bank_valid leaf_311)

abbrev simplex_169 := weights_312
theorem good_root_169 : Good simplex_169 := (terminal _ _ bank_valid leaf_312)

abbrev simplex_170 := weights_313
theorem good_root_170 : Good simplex_170 := (terminal _ _ bank_valid leaf_313)

abbrev simplex_171 := weights_314
theorem good_root_171 : Good simplex_171 := (terminal _ _ bank_valid leaf_314)

def cell_143 : Array ℕ := #[453348915115455481380864, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 227559901279856426508336, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_143 : Good cell_143 :=
  glue cell_143 weights_315 weights_316 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_315) (terminal _ _ bank_valid leaf_316)

abbrev simplex_172 := cell_143
theorem good_root_172 : Good simplex_172 := good_143

def cell_144 : Array ℕ := #[453348915115455481380864, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 454232626077621093924960, 887173104392063680608, 227118044109923747389536, 453348915115452253876248, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_144 : Good cell_144 :=
  glue cell_144 weights_317 weights_318 5 4 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_317) (terminal _ _ bank_valid leaf_318)

def cell_145 : Array ℕ := #[453348915115452253876248, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 454232626077621093924960, 887173104392063680608, 227118044109923747389536, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_145 : Good cell_145 :=
  glue cell_145 weights_319 weights_320 5 4 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_319) (terminal _ _ bank_valid leaf_320)

def cell_146 : Array ℕ := #[453348915115455481380864, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 454232626077621093924960, 887173104392063680608, 227118044109923747389536, 453348915115449026371632, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_146 : Good cell_146 :=
  glue cell_146 cell_144 cell_145 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_144 good_145

def cell_147 : Array ℕ := #[453348915115455481380864, 885447099847733723136, 151413185705820167356448, 152296896667998664802336, 454232626077621093924960, 887173104392063680608, 227118044109923747389536, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_147 : Good cell_147 :=
  glue cell_147 cell_146 weights_321 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) good_146 (terminal _ _ bank_valid leaf_321)

abbrev simplex_173 := cell_147
theorem good_root_173 : Good simplex_173 := good_147

def cell_148 : Array ℕ := #[453348915115455481380864, 885447099847733723136, 151413185705820167356448, 151412032784315560542240, 227117181107638722674736, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_148 : Good cell_148 :=
  glue cell_148 weights_322 weights_323 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_322) (terminal _ _ bank_valid leaf_323)

abbrev simplex_174 := cell_148
theorem good_root_174 : Good simplex_174 := good_148

abbrev simplex_175 := weights_324
theorem good_root_175 : Good simplex_175 := (terminal _ _ bank_valid leaf_324)

abbrev simplex_176 := weights_325
theorem good_root_176 : Good simplex_176 := (terminal _ _ bank_valid leaf_325)

abbrev simplex_177 := weights_326
theorem good_root_177 : Good simplex_177 := (terminal _ _ bank_valid leaf_326)

def cell_149 : Array ℕ := #[453348915115455481380864, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227559901279856426508336, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_149 : Good cell_149 :=
  glue cell_149 weights_327 weights_328 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_327) (terminal _ _ bank_valid leaf_328)

abbrev simplex_178 := cell_149
theorem good_root_178 : Good simplex_178 := good_149

def cell_150 : Array ℕ := #[453348915115455481380864, 885447099847733723136, 151413185705820167356448, 227118045798767177785392, 227117181107638722674736, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_150 : Good cell_150 :=
  glue cell_150 weights_329 weights_330 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_329) (terminal _ _ bank_valid leaf_330)

abbrev simplex_179 := cell_150
theorem good_root_179 : Good simplex_179 := good_150

def cell_151 : Array ℕ := #[453348915115455481380864, 885447099847733723136, 151413185705820167356448, 454232626077621093924960, 887173104392063680608, 151413183454020353671264, 227118044109923747389536, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_151 : Good cell_151 :=
  glue cell_151 weights_331 weights_332 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_331) (terminal _ _ bank_valid leaf_332)

abbrev simplex_180 := cell_151
theorem good_root_180 : Good simplex_180 := good_151

abbrev simplex_181 := weights_333
theorem good_root_181 : Good simplex_181 := (terminal _ _ bank_valid leaf_333)

abbrev simplex_182 := weights_334
theorem good_root_182 : Good simplex_182 := (terminal _ _ bank_valid leaf_334)

abbrev simplex_183 := weights_335
theorem good_root_183 : Good simplex_183 := (terminal _ _ bank_valid leaf_335)

abbrev simplex_184 := weights_336
theorem good_root_184 : Good simplex_184 := (terminal _ _ bank_valid leaf_336)

def cell_152 : Array ℕ := #[453348915115455481380864, 885447099847733723136, 227118045798767177785392, 227559901279856426508336, 227117181107638722674736, 454232626077621093924960, 887173104392063680608, 453348915115442571362400, 887176475494689325152]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem good_152 : Good cell_152 :=
  glue cell_152 weights_337 weights_338 7 0 (by decide) (by decide +kernel)
    (by decide +kernel) (terminal _ _ bank_valid leaf_337) (terminal _ _ bank_valid leaf_338)

abbrev simplex_185 := cell_152
theorem good_root_185 : Good simplex_185 := good_152

abbrev simplex_186 := weights_339
theorem good_root_186 : Good simplex_186 := (terminal _ _ bank_valid leaf_339)

abbrev simplex_187 := weights_340
theorem good_root_187 : Good simplex_187 := (terminal _ _ bank_valid leaf_340)

abbrev simplex_188 := weights_341
theorem good_root_188 : Good simplex_188 := (terminal _ _ bank_valid leaf_341)

abbrev simplex_189 := weights_342
theorem good_root_189 : Good simplex_189 := (terminal _ _ bank_valid leaf_342)

end W160AllCells
