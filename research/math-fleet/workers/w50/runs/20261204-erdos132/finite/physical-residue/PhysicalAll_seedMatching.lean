import PhysicalDirect_seedMatching_0
import PhysicalDirect_seedMatching_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.PhysicalMinorCertificate

theorem all_seedMatching_0 (k : Nat) (hk : k<4096) :
    ∃w,check catalogue ((seed true) k) w=true := by
  by_cases split2 : k<2048
  · by_cases split4 : k<1024
    · by_cases split6 : k<512
      · by_cases split8 : k<256
        · by_cases split10 : k<128
          · exact covered_seedMatching_0_0 (by omega) (by omega)
          · exact covered_seedMatching_0_128 (by omega) (by omega)
        · by_cases split10 : k<384
          · exact covered_seedMatching_0_256 (by omega) (by omega)
          · exact covered_seedMatching_0_384 (by omega) (by omega)
      · by_cases split8 : k<768
        · by_cases split10 : k<640
          · exact covered_seedMatching_0_512 (by omega) (by omega)
          · exact covered_seedMatching_0_640 (by omega) (by omega)
        · by_cases split10 : k<896
          · exact covered_seedMatching_0_768 (by omega) (by omega)
          · exact covered_seedMatching_0_896 (by omega) (by omega)
    · by_cases split6 : k<1536
      · by_cases split8 : k<1280
        · by_cases split10 : k<1152
          · exact covered_seedMatching_0_1024 (by omega) (by omega)
          · exact covered_seedMatching_0_1152 (by omega) (by omega)
        · by_cases split10 : k<1408
          · exact covered_seedMatching_0_1280 (by omega) (by omega)
          · exact covered_seedMatching_0_1408 (by omega) (by omega)
      · by_cases split8 : k<1792
        · by_cases split10 : k<1664
          · exact covered_seedMatching_0_1536 (by omega) (by omega)
          · exact covered_seedMatching_0_1664 (by omega) (by omega)
        · by_cases split10 : k<1920
          · exact covered_seedMatching_0_1792 (by omega) (by omega)
          · exact covered_seedMatching_0_1920 (by omega) (by omega)
  · by_cases split4 : k<3072
    · by_cases split6 : k<2560
      · by_cases split8 : k<2304
        · by_cases split10 : k<2176
          · exact covered_seedMatching_0_2048 (by omega) (by omega)
          · exact covered_seedMatching_0_2176 (by omega) (by omega)
        · by_cases split10 : k<2432
          · exact covered_seedMatching_0_2304 (by omega) (by omega)
          · exact covered_seedMatching_0_2432 (by omega) (by omega)
      · by_cases split8 : k<2816
        · by_cases split10 : k<2688
          · exact covered_seedMatching_0_2560 (by omega) (by omega)
          · exact covered_seedMatching_0_2688 (by omega) (by omega)
        · by_cases split10 : k<2944
          · exact covered_seedMatching_0_2816 (by omega) (by omega)
          · exact covered_seedMatching_0_2944 (by omega) (by omega)
    · by_cases split6 : k<3584
      · by_cases split8 : k<3328
        · by_cases split10 : k<3200
          · exact covered_seedMatching_0_3072 (by omega) (by omega)
          · exact covered_seedMatching_0_3200 (by omega) (by omega)
        · by_cases split10 : k<3456
          · exact covered_seedMatching_0_3328 (by omega) (by omega)
          · exact covered_seedMatching_0_3456 (by omega) (by omega)
      · by_cases split8 : k<3840
        · by_cases split10 : k<3712
          · exact covered_seedMatching_0_3584 (by omega) (by omega)
          · exact covered_seedMatching_0_3712 (by omega) (by omega)
        · by_cases split10 : k<3968
          · exact covered_seedMatching_0_3840 (by omega) (by omega)
          · exact covered_seedMatching_0_3968 (by omega) (by omega)


end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.all_seedMatching_0
