import TenFactorMaskBlock000
import TenFactorMaskBlock001
import TenFactorMaskBlock002
import TenFactorMaskBlock003
import TenFactorMaskBlock004
import TenFactorMaskBlock005
import TenFactorMaskBlock006
import TenFactorMaskBlock007
import TenFactorMaskBlock008
import TenFactorMaskBlock009
import TenFactorMaskBlock010
import TenFactorMaskBlock011
import TenFactorMaskBlock012
import TenFactorMaskBlock013
import TenFactorMaskBlock014
import TenFactorMaskBlock015
import TenFactorMaskBlock016
import TenFactorMaskBlock017
import TenFactorMaskBlock018
import TenFactorMaskBlock019
import TenFactorMaskBlock020
import TenFactorMaskBlock021
import TenFactorMaskBlock022
import TenFactorMaskBlock023
import TenFactorMaskBlock024
import TenFactorMaskBlock025
import TenFactorMaskBlock026
import TenFactorMaskBlock027
import TenFactorMaskBlock028
import TenFactorMaskBlock029
import TenFactorMaskBlock030
import TenFactorMaskBlock031
import TenFactorMaskBlock032
import TenFactorMaskBlock033
import TenFactorMaskBlock034
import TenFactorMaskBlock035
import TenFactorMaskBlock036
import TenFactorMaskBlock037
import TenFactorMaskBlock038
import TenFactorMaskBlock039
import TenFactorMaskBlock040
import TenFactorMaskBlock041
import TenFactorMaskBlock042
import TenFactorMaskBlock043
import TenFactorMaskBlock044
import TenFactorMaskBlock045
import TenFactorMaskBlock046
import TenFactorMaskBlock047
import TenFactorMaskBlock048
import TenFactorMaskBlock049
import TenFactorMaskBlock050
import TenFactorMaskBlock051
import TenFactorMaskBlock052
import TenFactorMaskBlock053
import TenFactorMaskBlock054
import TenFactorMaskBlock055
import TenFactorMaskBlock056
import TenFactorMaskBlock057
import TenFactorMaskBlock058
import TenFactorMaskBlock059
import TenFactorMaskBlock060
import TenFactorMaskBlock061
import TenFactorMaskBlock062
import TenFactorMaskBlock063
import TenFactorMaskBlock064
import TenFactorMaskBlock065
import TenFactorMaskBlock066
import TenFactorMaskBlock067
import TenFactorMaskBlock068
import TenFactorMaskBlock069
import TenFactorMaskBlock070
import TenFactorMaskBlock071
import TenFactorMaskBlock072
import TenFactorMaskBlock073
import TenFactorMaskBlock074
import TenFactorMaskBlock075
import TenFactorMaskBlock076
import TenFactorMaskBlock077
import TenFactorMaskBlock078
import TenFactorMaskBlock079
import TenFactorMaskBlock080

namespace A154258.TenFactorCertificate

private theorem combine_mask_bounds (first middle last : Nat)
    (left : ∀ choice, first ≤ choice → choice < middle →
      masks choice ⊆ Finset.range 255)
    (right : ∀ choice, middle ≤ choice → choice < last →
      masks choice ⊆ Finset.range 255) :
    ∀ choice, first ≤ choice → choice < last →
      masks choice ⊆ Finset.range 255 := by
  intro choice lower upper
  by_cases before : choice < middle
  · exact left choice lower before
  · exact right choice (by omega) upper

theorem masks_bounded : ∀ choice < 5148, masks choice ⊆ Finset.range 255 := by
  have all_bounds : ∀ choice, 0 ≤ choice → choice < 5148 →
      masks choice ⊆ Finset.range 255 :=
    combine_mask_bounds 0 2560 5148
      (combine_mask_bounds 0 1280 2560
        (combine_mask_bounds 0 640 1280
          (combine_mask_bounds 0 320 640
            (combine_mask_bounds 0 128 320
              (combine_mask_bounds 0 64 128
                (masks_bounded_000)
                (masks_bounded_001))
              (combine_mask_bounds 128 192 320
                (masks_bounded_002)
                (combine_mask_bounds 192 256 320
                  (masks_bounded_003)
                  (masks_bounded_004))))
            (combine_mask_bounds 320 448 640
              (combine_mask_bounds 320 384 448
                (masks_bounded_005)
                (masks_bounded_006))
              (combine_mask_bounds 448 512 640
                (masks_bounded_007)
                (combine_mask_bounds 512 576 640
                  (masks_bounded_008)
                  (masks_bounded_009)))))
          (combine_mask_bounds 640 960 1280
            (combine_mask_bounds 640 768 960
              (combine_mask_bounds 640 704 768
                (masks_bounded_010)
                (masks_bounded_011))
              (combine_mask_bounds 768 832 960
                (masks_bounded_012)
                (combine_mask_bounds 832 896 960
                  (masks_bounded_013)
                  (masks_bounded_014))))
            (combine_mask_bounds 960 1088 1280
              (combine_mask_bounds 960 1024 1088
                (masks_bounded_015)
                (masks_bounded_016))
              (combine_mask_bounds 1088 1152 1280
                (masks_bounded_017)
                (combine_mask_bounds 1152 1216 1280
                  (masks_bounded_018)
                  (masks_bounded_019))))))
        (combine_mask_bounds 1280 1920 2560
          (combine_mask_bounds 1280 1600 1920
            (combine_mask_bounds 1280 1408 1600
              (combine_mask_bounds 1280 1344 1408
                (masks_bounded_020)
                (masks_bounded_021))
              (combine_mask_bounds 1408 1472 1600
                (masks_bounded_022)
                (combine_mask_bounds 1472 1536 1600
                  (masks_bounded_023)
                  (masks_bounded_024))))
            (combine_mask_bounds 1600 1728 1920
              (combine_mask_bounds 1600 1664 1728
                (masks_bounded_025)
                (masks_bounded_026))
              (combine_mask_bounds 1728 1792 1920
                (masks_bounded_027)
                (combine_mask_bounds 1792 1856 1920
                  (masks_bounded_028)
                  (masks_bounded_029)))))
          (combine_mask_bounds 1920 2240 2560
            (combine_mask_bounds 1920 2048 2240
              (combine_mask_bounds 1920 1984 2048
                (masks_bounded_030)
                (masks_bounded_031))
              (combine_mask_bounds 2048 2112 2240
                (masks_bounded_032)
                (combine_mask_bounds 2112 2176 2240
                  (masks_bounded_033)
                  (masks_bounded_034))))
            (combine_mask_bounds 2240 2368 2560
              (combine_mask_bounds 2240 2304 2368
                (masks_bounded_035)
                (masks_bounded_036))
              (combine_mask_bounds 2368 2432 2560
                (masks_bounded_037)
                (combine_mask_bounds 2432 2496 2560
                  (masks_bounded_038)
                  (masks_bounded_039)))))))
      (combine_mask_bounds 2560 3840 5148
        (combine_mask_bounds 2560 3200 3840
          (combine_mask_bounds 2560 2880 3200
            (combine_mask_bounds 2560 2688 2880
              (combine_mask_bounds 2560 2624 2688
                (masks_bounded_040)
                (masks_bounded_041))
              (combine_mask_bounds 2688 2752 2880
                (masks_bounded_042)
                (combine_mask_bounds 2752 2816 2880
                  (masks_bounded_043)
                  (masks_bounded_044))))
            (combine_mask_bounds 2880 3008 3200
              (combine_mask_bounds 2880 2944 3008
                (masks_bounded_045)
                (masks_bounded_046))
              (combine_mask_bounds 3008 3072 3200
                (masks_bounded_047)
                (combine_mask_bounds 3072 3136 3200
                  (masks_bounded_048)
                  (masks_bounded_049)))))
          (combine_mask_bounds 3200 3520 3840
            (combine_mask_bounds 3200 3328 3520
              (combine_mask_bounds 3200 3264 3328
                (masks_bounded_050)
                (masks_bounded_051))
              (combine_mask_bounds 3328 3392 3520
                (masks_bounded_052)
                (combine_mask_bounds 3392 3456 3520
                  (masks_bounded_053)
                  (masks_bounded_054))))
            (combine_mask_bounds 3520 3648 3840
              (combine_mask_bounds 3520 3584 3648
                (masks_bounded_055)
                (masks_bounded_056))
              (combine_mask_bounds 3648 3712 3840
                (masks_bounded_057)
                (combine_mask_bounds 3712 3776 3840
                  (masks_bounded_058)
                  (masks_bounded_059))))))
        (combine_mask_bounds 3840 4480 5148
          (combine_mask_bounds 3840 4160 4480
            (combine_mask_bounds 3840 3968 4160
              (combine_mask_bounds 3840 3904 3968
                (masks_bounded_060)
                (masks_bounded_061))
              (combine_mask_bounds 3968 4032 4160
                (masks_bounded_062)
                (combine_mask_bounds 4032 4096 4160
                  (masks_bounded_063)
                  (masks_bounded_064))))
            (combine_mask_bounds 4160 4288 4480
              (combine_mask_bounds 4160 4224 4288
                (masks_bounded_065)
                (masks_bounded_066))
              (combine_mask_bounds 4288 4352 4480
                (masks_bounded_067)
                (combine_mask_bounds 4352 4416 4480
                  (masks_bounded_068)
                  (masks_bounded_069)))))
          (combine_mask_bounds 4480 4800 5148
            (combine_mask_bounds 4480 4608 4800
              (combine_mask_bounds 4480 4544 4608
                (masks_bounded_070)
                (masks_bounded_071))
              (combine_mask_bounds 4608 4672 4800
                (masks_bounded_072)
                (combine_mask_bounds 4672 4736 4800
                  (masks_bounded_073)
                  (masks_bounded_074))))
            (combine_mask_bounds 4800 4992 5148
              (combine_mask_bounds 4800 4864 4992
                (masks_bounded_075)
                (combine_mask_bounds 4864 4928 4992
                  (masks_bounded_076)
                  (masks_bounded_077)))
              (combine_mask_bounds 4992 5056 5148
                (masks_bounded_078)
                (combine_mask_bounds 5056 5120 5148
                  (masks_bounded_079)
                  (masks_bounded_080)))))))
  intro choice within
  exact all_bounds choice (Nat.zero_le choice) within

#print axioms masks_bounded

end A154258.TenFactorCertificate
