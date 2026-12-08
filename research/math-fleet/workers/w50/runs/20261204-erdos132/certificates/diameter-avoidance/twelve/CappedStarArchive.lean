import CappedStarPageH00
import CappedStarPageH01
import CappedStarPageH02
import CappedStarPageH03
import CappedStarPageH04
import CappedStarPageH05
import CappedStarPageH06
import CappedStarPageH07
import CappedStarPageH08
import CappedStarPageH09
import CappedStarPageH10
import CappedStarPageH11
import CappedStarPageH12
import CappedStarPageH13
import CappedStarPageH14
import CappedStarPageH15
import CappedStarPageH16
import CappedStarPageH17
import CappedStarPageH18
import CappedStarPageH19
import CappedStarPageH20
import CappedStarPageH21
import CappedStarPageH22
import CappedStarPageH23
import CappedStarPageP00
import CappedStarPageP01
import CappedStarPageP02
import CappedStarPageP03
import CappedStarPageP04
import CappedStarPageP05
import CappedStarPageP06
import CappedStarPageP07
import CappedStarPageP08
import CappedStarPageP09
import CappedStarPageP10
import CappedStarPageP11
import CappedStarPageP12
import CappedStarPageP13
import CappedStarPageP14
import CappedStarPageP15
import CappedStarPageP16
import CappedStarPageP17
import CappedStarPageP18
import CappedStarPageP19
import CappedStarPageP20
import CappedStarPageP21
import CappedStarPageP22
import CappedStarPageP23
import CappedStarPageP24
import CappedStarPageP25
import CappedStarPageP26
import CappedStarPageP27
import CappedStarPageP28
import CappedStarPageP29
import CappedStarPageP30
import CappedStarPageP31
import CappedStarPageP32
import CappedStarPageP33
import CappedStarPageP34
import CappedStarPageP35
import CappedStarPageP36
import CappedStarPageP37
import CappedStarPageP38
import CappedStarPageP39
import CappedStarPageP40
import CappedStarPageP41
import CappedStarPageP42
import CappedStarPageP43
import CappedStarPageP44
import CappedStarPageP45
import CappedStarPageP46
import CappedStarPageP47

namespace Erdos132.CappedStar

private theorem hex_number (k : ℕ) (bound : k<1444) : checked .hex (entry .hex k)=true := by
  by_cases cutH00_H23 : k<722
  · by_cases cutH00_H11 : k<361
    · by_cases cutH00_H05 : k<180
      · by_cases cutH00_H02 : k<60
        · exact page_entry PageH00.numeric (by omega) (by omega)
        · by_cases cutH01_H02 : k<120
          · exact page_entry PageH01.numeric (by omega) (by omega)
          · exact page_entry PageH02.numeric (by omega) (by omega)
      · by_cases cutH03_H05 : k<240
        · exact page_entry PageH03.numeric (by omega) (by omega)
        · by_cases cutH04_H05 : k<300
          · exact page_entry PageH04.numeric (by omega) (by omega)
          · exact page_entry PageH05.numeric (by omega) (by omega)
    · by_cases cutH06_H11 : k<541
      · by_cases cutH06_H08 : k<421
        · exact page_entry PageH06.numeric (by omega) (by omega)
        · by_cases cutH07_H08 : k<481
          · exact page_entry PageH07.numeric (by omega) (by omega)
          · exact page_entry PageH08.numeric (by omega) (by omega)
      · by_cases cutH09_H11 : k<601
        · exact page_entry PageH09.numeric (by omega) (by omega)
        · by_cases cutH10_H11 : k<661
          · exact page_entry PageH10.numeric (by omega) (by omega)
          · exact page_entry PageH11.numeric (by omega) (by omega)
  · by_cases cutH12_H23 : k<1083
    · by_cases cutH12_H17 : k<902
      · by_cases cutH12_H14 : k<782
        · exact page_entry PageH12.numeric (by omega) (by omega)
        · by_cases cutH13_H14 : k<842
          · exact page_entry PageH13.numeric (by omega) (by omega)
          · exact page_entry PageH14.numeric (by omega) (by omega)
      · by_cases cutH15_H17 : k<962
        · exact page_entry PageH15.numeric (by omega) (by omega)
        · by_cases cutH16_H17 : k<1022
          · exact page_entry PageH16.numeric (by omega) (by omega)
          · exact page_entry PageH17.numeric (by omega) (by omega)
    · by_cases cutH18_H23 : k<1263
      · by_cases cutH18_H20 : k<1143
        · exact page_entry PageH18.numeric (by omega) (by omega)
        · by_cases cutH19_H20 : k<1203
          · exact page_entry PageH19.numeric (by omega) (by omega)
          · exact page_entry PageH20.numeric (by omega) (by omega)
      · by_cases cutH21_H23 : k<1323
        · exact page_entry PageH21.numeric (by omega) (by omega)
        · by_cases cutH22_H23 : k<1383
          · exact page_entry PageH22.numeric (by omega) (by omega)
          · exact page_entry PageH23.numeric (by omega) (by omega)

private theorem hex_cover (k : ℕ) (bound : k<16384) : ∃h,matchHint .hex k h=true := by
  by_cases cutH00_H23 : k<8192
  · by_cases cutH00_H11 : k<4096
    · by_cases cutH00_H05 : k<2048
      · by_cases cutH00_H02 : k<682
        · apply page_hint PageH00.hints PageH00.cover (by omega)
          rw [PageH00.length_eq]
          omega
        · by_cases cutH01_H02 : k<1365
          · apply page_hint PageH01.hints PageH01.cover (by omega)
            rw [PageH01.length_eq]
            omega
          · apply page_hint PageH02.hints PageH02.cover (by omega)
            rw [PageH02.length_eq]
            omega
      · by_cases cutH03_H05 : k<2730
        · apply page_hint PageH03.hints PageH03.cover (by omega)
          rw [PageH03.length_eq]
          omega
        · by_cases cutH04_H05 : k<3413
          · apply page_hint PageH04.hints PageH04.cover (by omega)
            rw [PageH04.length_eq]
            omega
          · apply page_hint PageH05.hints PageH05.cover (by omega)
            rw [PageH05.length_eq]
            omega
    · by_cases cutH06_H11 : k<6144
      · by_cases cutH06_H08 : k<4778
        · apply page_hint PageH06.hints PageH06.cover (by omega)
          rw [PageH06.length_eq]
          omega
        · by_cases cutH07_H08 : k<5461
          · apply page_hint PageH07.hints PageH07.cover (by omega)
            rw [PageH07.length_eq]
            omega
          · apply page_hint PageH08.hints PageH08.cover (by omega)
            rw [PageH08.length_eq]
            omega
      · by_cases cutH09_H11 : k<6826
        · apply page_hint PageH09.hints PageH09.cover (by omega)
          rw [PageH09.length_eq]
          omega
        · by_cases cutH10_H11 : k<7509
          · apply page_hint PageH10.hints PageH10.cover (by omega)
            rw [PageH10.length_eq]
            omega
          · apply page_hint PageH11.hints PageH11.cover (by omega)
            rw [PageH11.length_eq]
            omega
  · by_cases cutH12_H23 : k<12288
    · by_cases cutH12_H17 : k<10240
      · by_cases cutH12_H14 : k<8874
        · apply page_hint PageH12.hints PageH12.cover (by omega)
          rw [PageH12.length_eq]
          omega
        · by_cases cutH13_H14 : k<9557
          · apply page_hint PageH13.hints PageH13.cover (by omega)
            rw [PageH13.length_eq]
            omega
          · apply page_hint PageH14.hints PageH14.cover (by omega)
            rw [PageH14.length_eq]
            omega
      · by_cases cutH15_H17 : k<10922
        · apply page_hint PageH15.hints PageH15.cover (by omega)
          rw [PageH15.length_eq]
          omega
        · by_cases cutH16_H17 : k<11605
          · apply page_hint PageH16.hints PageH16.cover (by omega)
            rw [PageH16.length_eq]
            omega
          · apply page_hint PageH17.hints PageH17.cover (by omega)
            rw [PageH17.length_eq]
            omega
    · by_cases cutH18_H23 : k<14336
      · by_cases cutH18_H20 : k<12970
        · apply page_hint PageH18.hints PageH18.cover (by omega)
          rw [PageH18.length_eq]
          omega
        · by_cases cutH19_H20 : k<13653
          · apply page_hint PageH19.hints PageH19.cover (by omega)
            rw [PageH19.length_eq]
            omega
          · apply page_hint PageH20.hints PageH20.cover (by omega)
            rw [PageH20.length_eq]
            omega
      · by_cases cutH21_H23 : k<15018
        · apply page_hint PageH21.hints PageH21.cover (by omega)
          rw [PageH21.length_eq]
          omega
        · by_cases cutH22_H23 : k<15701
          · apply page_hint PageH22.hints PageH22.cover (by omega)
            rw [PageH22.length_eq]
            omega
          · apply page_hint PageH23.hints PageH23.cover (by omega)
            rw [PageH23.length_eq]
            omega

private theorem hept_number (k : ℕ) (bound : k<3648) : checked .hept (entry .hept k)=true := by
  by_cases cutP00_P47 : k<1824
  · by_cases cutP00_P23 : k<912
    · by_cases cutP00_P11 : k<456
      · by_cases cutP00_P05 : k<228
        · by_cases cutP00_P02 : k<76
          · exact page_entry PageP00.numeric (by omega) (by omega)
          · by_cases cutP01_P02 : k<152
            · exact page_entry PageP01.numeric (by omega) (by omega)
            · exact page_entry PageP02.numeric (by omega) (by omega)
        · by_cases cutP03_P05 : k<304
          · exact page_entry PageP03.numeric (by omega) (by omega)
          · by_cases cutP04_P05 : k<380
            · exact page_entry PageP04.numeric (by omega) (by omega)
            · exact page_entry PageP05.numeric (by omega) (by omega)
      · by_cases cutP06_P11 : k<684
        · by_cases cutP06_P08 : k<532
          · exact page_entry PageP06.numeric (by omega) (by omega)
          · by_cases cutP07_P08 : k<608
            · exact page_entry PageP07.numeric (by omega) (by omega)
            · exact page_entry PageP08.numeric (by omega) (by omega)
        · by_cases cutP09_P11 : k<760
          · exact page_entry PageP09.numeric (by omega) (by omega)
          · by_cases cutP10_P11 : k<836
            · exact page_entry PageP10.numeric (by omega) (by omega)
            · exact page_entry PageP11.numeric (by omega) (by omega)
    · by_cases cutP12_P23 : k<1368
      · by_cases cutP12_P17 : k<1140
        · by_cases cutP12_P14 : k<988
          · exact page_entry PageP12.numeric (by omega) (by omega)
          · by_cases cutP13_P14 : k<1064
            · exact page_entry PageP13.numeric (by omega) (by omega)
            · exact page_entry PageP14.numeric (by omega) (by omega)
        · by_cases cutP15_P17 : k<1216
          · exact page_entry PageP15.numeric (by omega) (by omega)
          · by_cases cutP16_P17 : k<1292
            · exact page_entry PageP16.numeric (by omega) (by omega)
            · exact page_entry PageP17.numeric (by omega) (by omega)
      · by_cases cutP18_P23 : k<1596
        · by_cases cutP18_P20 : k<1444
          · exact page_entry PageP18.numeric (by omega) (by omega)
          · by_cases cutP19_P20 : k<1520
            · exact page_entry PageP19.numeric (by omega) (by omega)
            · exact page_entry PageP20.numeric (by omega) (by omega)
        · by_cases cutP21_P23 : k<1672
          · exact page_entry PageP21.numeric (by omega) (by omega)
          · by_cases cutP22_P23 : k<1748
            · exact page_entry PageP22.numeric (by omega) (by omega)
            · exact page_entry PageP23.numeric (by omega) (by omega)
  · by_cases cutP24_P47 : k<2736
    · by_cases cutP24_P35 : k<2280
      · by_cases cutP24_P29 : k<2052
        · by_cases cutP24_P26 : k<1900
          · exact page_entry PageP24.numeric (by omega) (by omega)
          · by_cases cutP25_P26 : k<1976
            · exact page_entry PageP25.numeric (by omega) (by omega)
            · exact page_entry PageP26.numeric (by omega) (by omega)
        · by_cases cutP27_P29 : k<2128
          · exact page_entry PageP27.numeric (by omega) (by omega)
          · by_cases cutP28_P29 : k<2204
            · exact page_entry PageP28.numeric (by omega) (by omega)
            · exact page_entry PageP29.numeric (by omega) (by omega)
      · by_cases cutP30_P35 : k<2508
        · by_cases cutP30_P32 : k<2356
          · exact page_entry PageP30.numeric (by omega) (by omega)
          · by_cases cutP31_P32 : k<2432
            · exact page_entry PageP31.numeric (by omega) (by omega)
            · exact page_entry PageP32.numeric (by omega) (by omega)
        · by_cases cutP33_P35 : k<2584
          · exact page_entry PageP33.numeric (by omega) (by omega)
          · by_cases cutP34_P35 : k<2660
            · exact page_entry PageP34.numeric (by omega) (by omega)
            · exact page_entry PageP35.numeric (by omega) (by omega)
    · by_cases cutP36_P47 : k<3192
      · by_cases cutP36_P41 : k<2964
        · by_cases cutP36_P38 : k<2812
          · exact page_entry PageP36.numeric (by omega) (by omega)
          · by_cases cutP37_P38 : k<2888
            · exact page_entry PageP37.numeric (by omega) (by omega)
            · exact page_entry PageP38.numeric (by omega) (by omega)
        · by_cases cutP39_P41 : k<3040
          · exact page_entry PageP39.numeric (by omega) (by omega)
          · by_cases cutP40_P41 : k<3116
            · exact page_entry PageP40.numeric (by omega) (by omega)
            · exact page_entry PageP41.numeric (by omega) (by omega)
      · by_cases cutP42_P47 : k<3420
        · by_cases cutP42_P44 : k<3268
          · exact page_entry PageP42.numeric (by omega) (by omega)
          · by_cases cutP43_P44 : k<3344
            · exact page_entry PageP43.numeric (by omega) (by omega)
            · exact page_entry PageP44.numeric (by omega) (by omega)
        · by_cases cutP45_P47 : k<3496
          · exact page_entry PageP45.numeric (by omega) (by omega)
          · by_cases cutP46_P47 : k<3572
            · exact page_entry PageP46.numeric (by omega) (by omega)
            · exact page_entry PageP47.numeric (by omega) (by omega)

private theorem hept_cover (k : ℕ) (bound : k<78125) : ∃h,matchHint .hept k h=true := by
  by_cases cutP00_P47 : k<39062
  · by_cases cutP00_P23 : k<19531
    · by_cases cutP00_P11 : k<9765
      · by_cases cutP00_P05 : k<4882
        · by_cases cutP00_P02 : k<1627
          · apply page_hint PageP00.hints PageP00.cover (by omega)
            rw [PageP00.length_eq]
            omega
          · by_cases cutP01_P02 : k<3255
            · apply page_hint PageP01.hints PageP01.cover (by omega)
              rw [PageP01.length_eq]
              omega
            · apply page_hint PageP02.hints PageP02.cover (by omega)
              rw [PageP02.length_eq]
              omega
        · by_cases cutP03_P05 : k<6510
          · apply page_hint PageP03.hints PageP03.cover (by omega)
            rw [PageP03.length_eq]
            omega
          · by_cases cutP04_P05 : k<8138
            · apply page_hint PageP04.hints PageP04.cover (by omega)
              rw [PageP04.length_eq]
              omega
            · apply page_hint PageP05.hints PageP05.cover (by omega)
              rw [PageP05.length_eq]
              omega
      · by_cases cutP06_P11 : k<14648
        · by_cases cutP06_P08 : k<11393
          · apply page_hint PageP06.hints PageP06.cover (by omega)
            rw [PageP06.length_eq]
            omega
          · by_cases cutP07_P08 : k<13020
            · apply page_hint PageP07.hints PageP07.cover (by omega)
              rw [PageP07.length_eq]
              omega
            · apply page_hint PageP08.hints PageP08.cover (by omega)
              rw [PageP08.length_eq]
              omega
        · by_cases cutP09_P11 : k<16276
          · apply page_hint PageP09.hints PageP09.cover (by omega)
            rw [PageP09.length_eq]
            omega
          · by_cases cutP10_P11 : k<17903
            · apply page_hint PageP10.hints PageP10.cover (by omega)
              rw [PageP10.length_eq]
              omega
            · apply page_hint PageP11.hints PageP11.cover (by omega)
              rw [PageP11.length_eq]
              omega
    · by_cases cutP12_P23 : k<29296
      · by_cases cutP12_P17 : k<24414
        · by_cases cutP12_P14 : k<21158
          · apply page_hint PageP12.hints PageP12.cover (by omega)
            rw [PageP12.length_eq]
            omega
          · by_cases cutP13_P14 : k<22786
            · apply page_hint PageP13.hints PageP13.cover (by omega)
              rw [PageP13.length_eq]
              omega
            · apply page_hint PageP14.hints PageP14.cover (by omega)
              rw [PageP14.length_eq]
              omega
        · by_cases cutP15_P17 : k<26041
          · apply page_hint PageP15.hints PageP15.cover (by omega)
            rw [PageP15.length_eq]
            omega
          · by_cases cutP16_P17 : k<27669
            · apply page_hint PageP16.hints PageP16.cover (by omega)
              rw [PageP16.length_eq]
              omega
            · apply page_hint PageP17.hints PageP17.cover (by omega)
              rw [PageP17.length_eq]
              omega
      · by_cases cutP18_P23 : k<34179
        · by_cases cutP18_P20 : k<30924
          · apply page_hint PageP18.hints PageP18.cover (by omega)
            rw [PageP18.length_eq]
            omega
          · by_cases cutP19_P20 : k<32552
            · apply page_hint PageP19.hints PageP19.cover (by omega)
              rw [PageP19.length_eq]
              omega
            · apply page_hint PageP20.hints PageP20.cover (by omega)
              rw [PageP20.length_eq]
              omega
        · by_cases cutP21_P23 : k<35807
          · apply page_hint PageP21.hints PageP21.cover (by omega)
            rw [PageP21.length_eq]
            omega
          · by_cases cutP22_P23 : k<37434
            · apply page_hint PageP22.hints PageP22.cover (by omega)
              rw [PageP22.length_eq]
              omega
            · apply page_hint PageP23.hints PageP23.cover (by omega)
              rw [PageP23.length_eq]
              omega
  · by_cases cutP24_P47 : k<58593
    · by_cases cutP24_P35 : k<48828
      · by_cases cutP24_P29 : k<43945
        · by_cases cutP24_P26 : k<40690
          · apply page_hint PageP24.hints PageP24.cover (by omega)
            rw [PageP24.length_eq]
            omega
          · by_cases cutP25_P26 : k<42317
            · apply page_hint PageP25.hints PageP25.cover (by omega)
              rw [PageP25.length_eq]
              omega
            · apply page_hint PageP26.hints PageP26.cover (by omega)
              rw [PageP26.length_eq]
              omega
        · by_cases cutP27_P29 : k<45572
          · apply page_hint PageP27.hints PageP27.cover (by omega)
            rw [PageP27.length_eq]
            omega
          · by_cases cutP28_P29 : k<47200
            · apply page_hint PageP28.hints PageP28.cover (by omega)
              rw [PageP28.length_eq]
              omega
            · apply page_hint PageP29.hints PageP29.cover (by omega)
              rw [PageP29.length_eq]
              omega
      · by_cases cutP30_P35 : k<53710
        · by_cases cutP30_P32 : k<50455
          · apply page_hint PageP30.hints PageP30.cover (by omega)
            rw [PageP30.length_eq]
            omega
          · by_cases cutP31_P32 : k<52083
            · apply page_hint PageP31.hints PageP31.cover (by omega)
              rw [PageP31.length_eq]
              omega
            · apply page_hint PageP32.hints PageP32.cover (by omega)
              rw [PageP32.length_eq]
              omega
        · by_cases cutP33_P35 : k<55338
          · apply page_hint PageP33.hints PageP33.cover (by omega)
            rw [PageP33.length_eq]
            omega
          · by_cases cutP34_P35 : k<56966
            · apply page_hint PageP34.hints PageP34.cover (by omega)
              rw [PageP34.length_eq]
              omega
            · apply page_hint PageP35.hints PageP35.cover (by omega)
              rw [PageP35.length_eq]
              omega
    · by_cases cutP36_P47 : k<68359
      · by_cases cutP36_P41 : k<63476
        · by_cases cutP36_P38 : k<60221
          · apply page_hint PageP36.hints PageP36.cover (by omega)
            rw [PageP36.length_eq]
            omega
          · by_cases cutP37_P38 : k<61848
            · apply page_hint PageP37.hints PageP37.cover (by omega)
              rw [PageP37.length_eq]
              omega
            · apply page_hint PageP38.hints PageP38.cover (by omega)
              rw [PageP38.length_eq]
              omega
        · by_cases cutP39_P41 : k<65104
          · apply page_hint PageP39.hints PageP39.cover (by omega)
            rw [PageP39.length_eq]
            omega
          · by_cases cutP40_P41 : k<66731
            · apply page_hint PageP40.hints PageP40.cover (by omega)
              rw [PageP40.length_eq]
              omega
            · apply page_hint PageP41.hints PageP41.cover (by omega)
              rw [PageP41.length_eq]
              omega
      · by_cases cutP42_P47 : k<73242
        · by_cases cutP42_P44 : k<69986
          · apply page_hint PageP42.hints PageP42.cover (by omega)
            rw [PageP42.length_eq]
            omega
          · by_cases cutP43_P44 : k<71614
            · apply page_hint PageP43.hints PageP43.cover (by omega)
              rw [PageP43.length_eq]
              omega
            · apply page_hint PageP44.hints PageP44.cover (by omega)
              rw [PageP44.length_eq]
              omega
        · by_cases cutP45_P47 : k<74869
          · apply page_hint PageP45.hints PageP45.cover (by omega)
            rw [PageP45.length_eq]
            omega
          · by_cases cutP46_P47 : k<76497
            · apply page_hint PageP46.hints PageP46.cover (by omega)
              rw [PageP46.length_eq]
              omega
            · apply page_hint PageP47.hints PageP47.cover (by omega)
              rw [PageP47.length_eq]
              omega

/-- Every eligible measured seven-entry word has an arithmetically refuted
representative under a symmetry preserving its original squared distances. -/
theorem classified (c : Kind) (w : Nat) (bounded : w<radix c^7) (active : eligible c w=true) :
    ∃ (v : Nat) (k : Fin 16),checked c v=true ∧ eligible c v=true ∧
      ∀i : Fin 7,digit c v i.val=digit c w (action c k.val i).val := by
  obtain ⟨h,good⟩ : ∃h,matchHint c w h=true := by
    cases c
    · exact hex_cover _ bounded
    · exact hept_cover _ bounded
  obtain ⟨rangeOK,mapOK⟩ := of_decide_eq_true good
  obtain ⟨eligible',same⟩ := mapOK active
  refine ⟨entry c (h/16),⟨h%16,Nat.mod_lt _ (by decide)⟩,?_,eligible',same⟩
  cases c
  · exact hex_number _ rangeOK
  · exact hept_number _ rangeOK

end Erdos132.CappedStar
#print axioms Erdos132.CappedStar.classified
