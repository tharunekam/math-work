module

public import FourMWindow00
public import FourMWindow01
public import FourMWindow02
public import FourMWindow03
public import FourMWindow04
public import FourMWindow05
public import FourMWindow06
public import FourMWindow07
public import FourMWindow08
public import FourMWindow09
public import FourMWindow10
public import FourMWindow11
public import FourMWindow12
public import FourMWindow13
public import FourMWindow14
public import FourMWindow15
public import FourMWindow16
public import FourMWindow17
public import FourMWindow18
public import FourMWindow19
public import FourMWindow20
public import FourMWindow21
public import FourMWindow22
public import FourMWindow23
public import FourMWindow24
public import FourMWindow25
public import FourMWindow26
public import FourMWindow27
public import FourMWindow28
public import FourMWindow29
public import FourMWindow30
public import FourMWindow31
public import FourMWindow32
public import FourMWindow33
public import FourMWindow34
public import FourMWindow35
public import FourMWindow36
public import FourMWindow37
public import FourMWindow38
public import FourMWindow39
public import FourMWindow40
public import FourMWindow41
public import FourMWindow42
public import FourMWindow43
public import FourMWindow44
public import FourMWindow45
public import FourMWindow46
public import FourMWindow47
public import FourMWindow48
public import FourMWindow49
public import FourMWindow50
public import FourMWindow51
public import FourMWindow52
public import FourMWindow53
public import FourMWindow54
public import FourMWindow55
public import FourMWindow56
public import FourMWindow57
public import FourMWindow58
public import FourMWindow59
public import FourMWindow60
public import FourMWindow61
public import FourMWindowSound
set_option maxRecDepth 5000
set_option exponentiation.threshold 4004001
set_option maxHeartbeats 0

@[expose] public section
namespace A154258.Bits.Cert4004000.WindowCert
open A154258.Bits.Windows

theorem all_bits (n : Nat) (lo : 12 ≤ n) (hi : n ≤ 4004000) :
    (A154258.Bits.Multiplicity.marks P (rows.map Prod.fst)).three.testBit n = true := by
  by_cases h31_2031628 : n < 2031628
  · by_cases h15_983052 : n < 983052
    · by_cases h7_458764 : n < 458764
      · by_cases h3_196620 : n < 196620
        · by_cases h1_65548 : n < 65548
          · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 12) (width := 65536) (n := n) block00 (by omega) (by omega)
          · by_cases h1_131084 : n < 131084
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 65548) (width := 65536) (n := n) block01 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 131084) (width := 65536) (n := n) block02 (by omega) (by omega)
        · by_cases h2_327692 : n < 327692
          · by_cases h1_262156 : n < 262156
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 196620) (width := 65536) (n := n) block03 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 262156) (width := 65536) (n := n) block04 (by omega) (by omega)
          · by_cases h1_393228 : n < 393228
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 327692) (width := 65536) (n := n) block05 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 393228) (width := 65536) (n := n) block06 (by omega) (by omega)
      · by_cases h4_720908 : n < 720908
        · by_cases h2_589836 : n < 589836
          · by_cases h1_524300 : n < 524300
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 458764) (width := 65536) (n := n) block07 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 524300) (width := 65536) (n := n) block08 (by omega) (by omega)
          · by_cases h1_655372 : n < 655372
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 589836) (width := 65536) (n := n) block09 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 655372) (width := 65536) (n := n) block10 (by omega) (by omega)
        · by_cases h2_851980 : n < 851980
          · by_cases h1_786444 : n < 786444
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 720908) (width := 65536) (n := n) block11 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 786444) (width := 65536) (n := n) block12 (by omega) (by omega)
          · by_cases h1_917516 : n < 917516
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 851980) (width := 65536) (n := n) block13 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 917516) (width := 65536) (n := n) block14 (by omega) (by omega)
    · by_cases h8_1507340 : n < 1507340
      · by_cases h4_1245196 : n < 1245196
        · by_cases h2_1114124 : n < 1114124
          · by_cases h1_1048588 : n < 1048588
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 983052) (width := 65536) (n := n) block15 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1048588) (width := 65536) (n := n) block16 (by omega) (by omega)
          · by_cases h1_1179660 : n < 1179660
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1114124) (width := 65536) (n := n) block17 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1179660) (width := 65536) (n := n) block18 (by omega) (by omega)
        · by_cases h2_1376268 : n < 1376268
          · by_cases h1_1310732 : n < 1310732
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1245196) (width := 65536) (n := n) block19 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1310732) (width := 65536) (n := n) block20 (by omega) (by omega)
          · by_cases h1_1441804 : n < 1441804
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1376268) (width := 65536) (n := n) block21 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1441804) (width := 65536) (n := n) block22 (by omega) (by omega)
      · by_cases h4_1769484 : n < 1769484
        · by_cases h2_1638412 : n < 1638412
          · by_cases h1_1572876 : n < 1572876
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1507340) (width := 65536) (n := n) block23 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1572876) (width := 65536) (n := n) block24 (by omega) (by omega)
          · by_cases h1_1703948 : n < 1703948
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1638412) (width := 65536) (n := n) block25 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1703948) (width := 65536) (n := n) block26 (by omega) (by omega)
        · by_cases h2_1900556 : n < 1900556
          · by_cases h1_1835020 : n < 1835020
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1769484) (width := 65536) (n := n) block27 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1835020) (width := 65536) (n := n) block28 (by omega) (by omega)
          · by_cases h1_1966092 : n < 1966092
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1900556) (width := 65536) (n := n) block29 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 1966092) (width := 65536) (n := n) block30 (by omega) (by omega)
  · by_cases h15_3014668 : n < 3014668
    · by_cases h7_2490380 : n < 2490380
      · by_cases h3_2228236 : n < 2228236
        · by_cases h1_2097164 : n < 2097164
          · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2031628) (width := 65536) (n := n) block31 (by omega) (by omega)
          · by_cases h1_2162700 : n < 2162700
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2097164) (width := 65536) (n := n) block32 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2162700) (width := 65536) (n := n) block33 (by omega) (by omega)
        · by_cases h2_2359308 : n < 2359308
          · by_cases h1_2293772 : n < 2293772
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2228236) (width := 65536) (n := n) block34 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2293772) (width := 65536) (n := n) block35 (by omega) (by omega)
          · by_cases h1_2424844 : n < 2424844
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2359308) (width := 65536) (n := n) block36 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2424844) (width := 65536) (n := n) block37 (by omega) (by omega)
      · by_cases h4_2752524 : n < 2752524
        · by_cases h2_2621452 : n < 2621452
          · by_cases h1_2555916 : n < 2555916
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2490380) (width := 65536) (n := n) block38 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2555916) (width := 65536) (n := n) block39 (by omega) (by omega)
          · by_cases h1_2686988 : n < 2686988
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2621452) (width := 65536) (n := n) block40 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2686988) (width := 65536) (n := n) block41 (by omega) (by omega)
        · by_cases h2_2883596 : n < 2883596
          · by_cases h1_2818060 : n < 2818060
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2752524) (width := 65536) (n := n) block42 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2818060) (width := 65536) (n := n) block43 (by omega) (by omega)
          · by_cases h1_2949132 : n < 2949132
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2883596) (width := 65536) (n := n) block44 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 2949132) (width := 65536) (n := n) block45 (by omega) (by omega)
    · by_cases h8_3538956 : n < 3538956
      · by_cases h4_3276812 : n < 3276812
        · by_cases h2_3145740 : n < 3145740
          · by_cases h1_3080204 : n < 3080204
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3014668) (width := 65536) (n := n) block46 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3080204) (width := 65536) (n := n) block47 (by omega) (by omega)
          · by_cases h1_3211276 : n < 3211276
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3145740) (width := 65536) (n := n) block48 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3211276) (width := 65536) (n := n) block49 (by omega) (by omega)
        · by_cases h2_3407884 : n < 3407884
          · by_cases h1_3342348 : n < 3342348
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3276812) (width := 65536) (n := n) block50 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3342348) (width := 65536) (n := n) block51 (by omega) (by omega)
          · by_cases h1_3473420 : n < 3473420
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3407884) (width := 65536) (n := n) block52 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3473420) (width := 65536) (n := n) block53 (by omega) (by omega)
      · by_cases h4_3801100 : n < 3801100
        · by_cases h2_3670028 : n < 3670028
          · by_cases h1_3604492 : n < 3604492
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3538956) (width := 65536) (n := n) block54 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3604492) (width := 65536) (n := n) block55 (by omega) (by omega)
          · by_cases h1_3735564 : n < 3735564
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3670028) (width := 65536) (n := n) block56 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3735564) (width := 65536) (n := n) block57 (by omega) (by omega)
        · by_cases h2_3932172 : n < 3932172
          · by_cases h1_3866636 : n < 3866636
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3801100) (width := 65536) (n := n) block58 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3866636) (width := 65536) (n := n) block59 (by omega) (by omega)
          · by_cases h1_3997708 : n < 3997708
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3932172) (width := 65536) (n := n) block60 (by omega) (by omega)
            · exact global_of_window (P := P) (us := rows.map Prod.fst) (base := 3997708) (width := 6293) (n := n) block61 (by omega) (by omega)

#print axioms all_bits
end A154258.Bits.Cert4004000.WindowCert
