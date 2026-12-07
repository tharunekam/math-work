import PhysicalDirect_n9_0
import PhysicalDirect_n9_1
import PhysicalDirect_n9_2
import PhysicalDirect_n9_3
import PhysicalDirect_n9_4
import PhysicalDirect_n9_5
import PhysicalDirect_n9_6
import PhysicalDirect_n9_7
import PhysicalDirect_n9_8
import PhysicalDirect_n9_9
import PhysicalDirect_n9_10
import PhysicalDirect_n9_11
import PhysicalDirect_n9_12

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.PhysicalMinorCertificate

theorem all_n9_0 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![0]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_0_0 (by omega) (by omega)
    · exact covered_n9_0_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_0_256 (by omega) (by omega)
    · exact covered_n9_0_384 (by omega) (by omega)

theorem all_n9_1 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![1]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_1_0 (by omega) (by omega)
    · exact covered_n9_1_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_1_256 (by omega) (by omega)
    · exact covered_n9_1_384 (by omega) (by omega)

theorem all_n9_2 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![2]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_2_0 (by omega) (by omega)
    · exact covered_n9_2_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_2_256 (by omega) (by omega)
    · exact covered_n9_2_384 (by omega) (by omega)

theorem all_n9_3 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![3]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_3_0 (by omega) (by omega)
    · exact covered_n9_3_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_3_256 (by omega) (by omega)
    · exact covered_n9_3_384 (by omega) (by omega)

theorem all_n9_4 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![4]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_4_0 (by omega) (by omega)
    · exact covered_n9_4_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_4_256 (by omega) (by omega)
    · exact covered_n9_4_384 (by omega) (by omega)

theorem all_n9_5 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![5]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_5_0 (by omega) (by omega)
    · exact covered_n9_5_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_5_256 (by omega) (by omega)
    · exact covered_n9_5_384 (by omega) (by omega)

theorem all_n9_6 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![6]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_6_0 (by omega) (by omega)
    · exact covered_n9_6_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_6_256 (by omega) (by omega)
    · exact covered_n9_6_384 (by omega) (by omega)

theorem all_n9_7 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![7]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_7_0 (by omega) (by omega)
    · exact covered_n9_7_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_7_256 (by omega) (by omega)
    · exact covered_n9_7_384 (by omega) (by omega)

theorem all_n9_8 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![8]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_8_0 (by omega) (by omega)
    · exact covered_n9_8_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_8_256 (by omega) (by omega)
    · exact covered_n9_8_384 (by omega) (by omega)

theorem all_n9_9 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![9]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_9_0 (by omega) (by omega)
    · exact covered_n9_9_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_9_256 (by omega) (by omega)
    · exact covered_n9_9_384 (by omega) (by omega)

theorem all_n9_10 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![10]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_10_0 (by omega) (by omega)
    · exact covered_n9_10_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_10_256 (by omega) (by omega)
    · exact covered_n9_10_384 (by omega) (by omega)

theorem all_n9_11 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![11]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_11_0 (by omega) (by omega)
    · exact covered_n9_11_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_11_256 (by omega) (by omega)
    · exact covered_n9_11_384 (by omega) (by omega)

theorem all_n9_12 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![12]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_12_0 (by omega) (by omega)
    · exact covered_n9_12_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_12_256 (by omega) (by omega)
    · exact covered_n9_12_384 (by omega) (by omega)

theorem all_n9_13 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![13]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_13_0 (by omega) (by omega)
    · exact covered_n9_13_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_13_256 (by omega) (by omega)
    · exact covered_n9_13_384 (by omega) (by omega)

theorem all_n9_14 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![14]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_14_0 (by omega) (by omega)
    · exact covered_n9_14_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_14_256 (by omega) (by omega)
    · exact covered_n9_14_384 (by omega) (by omega)

theorem all_n9_15 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![15]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_15_0 (by omega) (by omega)
    · exact covered_n9_15_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_15_256 (by omega) (by omega)
    · exact covered_n9_15_384 (by omega) (by omega)

theorem all_n9_16 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![16]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_16_0 (by omega) (by omega)
    · exact covered_n9_16_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_16_256 (by omega) (by omega)
    · exact covered_n9_16_384 (by omega) (by omega)

theorem all_n9_17 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![17]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_17_0 (by omega) (by omega)
    · exact covered_n9_17_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_17_256 (by omega) (by omega)
    · exact covered_n9_17_384 (by omega) (by omega)

theorem all_n9_18 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![18]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_18_0 (by omega) (by omega)
    · exact covered_n9_18_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_18_256 (by omega) (by omega)
    · exact covered_n9_18_384 (by omega) (by omega)

theorem all_n9_19 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![19]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_19_0 (by omega) (by omega)
    · exact covered_n9_19_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_19_256 (by omega) (by omega)
    · exact covered_n9_19_384 (by omega) (by omega)

theorem all_n9_20 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![20]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_20_0 (by omega) (by omega)
    · exact covered_n9_20_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_20_256 (by omega) (by omega)
    · exact covered_n9_20_384 (by omega) (by omega)

theorem all_n9_21 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![21]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_21_0 (by omega) (by omega)
    · exact covered_n9_21_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_21_256 (by omega) (by omega)
    · exact covered_n9_21_384 (by omega) (by omega)

theorem all_n9_22 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![22]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_22_0 (by omega) (by omega)
    · exact covered_n9_22_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_22_256 (by omega) (by omega)
    · exact covered_n9_22_384 (by omega) (by omega)

theorem all_n9_23 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![23]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_23_0 (by omega) (by omega)
    · exact covered_n9_23_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_23_256 (by omega) (by omega)
    · exact covered_n9_23_384 (by omega) (by omega)

theorem all_n9_24 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![24]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_24_0 (by omega) (by omega)
    · exact covered_n9_24_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_24_256 (by omega) (by omega)
    · exact covered_n9_24_384 (by omega) (by omega)

theorem all_n9_25 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![25]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_25_0 (by omega) (by omega)
    · exact covered_n9_25_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_25_256 (by omega) (by omega)
    · exact covered_n9_25_384 (by omega) (by omega)

theorem all_n9_26 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![26]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_26_0 (by omega) (by omega)
    · exact covered_n9_26_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_26_256 (by omega) (by omega)
    · exact covered_n9_26_384 (by omega) (by omega)

theorem all_n9_27 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![27]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_27_0 (by omega) (by omega)
    · exact covered_n9_27_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_27_256 (by omega) (by omega)
    · exact covered_n9_27_384 (by omega) (by omega)

theorem all_n9_28 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![28]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_28_0 (by omega) (by omega)
    · exact covered_n9_28_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_28_256 (by omega) (by omega)
    · exact covered_n9_28_384 (by omega) (by omega)

theorem all_n9_29 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![29]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_29_0 (by omega) (by omega)
    · exact covered_n9_29_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_29_256 (by omega) (by omega)
    · exact covered_n9_29_384 (by omega) (by omega)

theorem all_n9_30 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![30]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_30_0 (by omega) (by omega)
    · exact covered_n9_30_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_30_256 (by omega) (by omega)
    · exact covered_n9_30_384 (by omega) (by omega)

theorem all_n9_31 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![31]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_31_0 (by omega) (by omega)
    · exact covered_n9_31_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_31_256 (by omega) (by omega)
    · exact covered_n9_31_384 (by omega) (by omega)

theorem all_n9_32 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![32]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_32_0 (by omega) (by omega)
    · exact covered_n9_32_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_32_256 (by omega) (by omega)
    · exact covered_n9_32_384 (by omega) (by omega)

theorem all_n9_33 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![33]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_33_0 (by omega) (by omega)
    · exact covered_n9_33_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_33_256 (by omega) (by omega)
    · exact covered_n9_33_384 (by omega) (by omega)

theorem all_n9_34 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![34]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_34_0 (by omega) (by omega)
    · exact covered_n9_34_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_34_256 (by omega) (by omega)
    · exact covered_n9_34_384 (by omega) (by omega)

theorem all_n9_35 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![35]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_35_0 (by omega) (by omega)
    · exact covered_n9_35_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_35_256 (by omega) (by omega)
    · exact covered_n9_35_384 (by omega) (by omega)

theorem all_n9_36 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![36]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_36_0 (by omega) (by omega)
    · exact covered_n9_36_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_36_256 (by omega) (by omega)
    · exact covered_n9_36_384 (by omega) (by omega)

theorem all_n9_37 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![37]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_37_0 (by omega) (by omega)
    · exact covered_n9_37_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_37_256 (by omega) (by omega)
    · exact covered_n9_37_384 (by omega) (by omega)

theorem all_n9_38 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![38]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_38_0 (by omega) (by omega)
    · exact covered_n9_38_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_38_256 (by omega) (by omega)
    · exact covered_n9_38_384 (by omega) (by omega)

theorem all_n9_39 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![39]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_39_0 (by omega) (by omega)
    · exact covered_n9_39_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_39_256 (by omega) (by omega)
    · exact covered_n9_39_384 (by omega) (by omega)

theorem all_n9_40 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![40]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_40_0 (by omega) (by omega)
    · exact covered_n9_40_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_40_256 (by omega) (by omega)
    · exact covered_n9_40_384 (by omega) (by omega)

theorem all_n9_41 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![41]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_41_0 (by omega) (by omega)
    · exact covered_n9_41_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_41_256 (by omega) (by omega)
    · exact covered_n9_41_384 (by omega) (by omega)

theorem all_n9_42 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![42]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_42_0 (by omega) (by omega)
    · exact covered_n9_42_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_42_256 (by omega) (by omega)
    · exact covered_n9_42_384 (by omega) (by omega)

theorem all_n9_43 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![43]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_43_0 (by omega) (by omega)
    · exact covered_n9_43_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_43_256 (by omega) (by omega)
    · exact covered_n9_43_384 (by omega) (by omega)

theorem all_n9_44 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![44]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_44_0 (by omega) (by omega)
    · exact covered_n9_44_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_44_256 (by omega) (by omega)
    · exact covered_n9_44_384 (by omega) (by omega)

theorem all_n9_45 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![45]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_45_0 (by omega) (by omega)
    · exact covered_n9_45_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_45_256 (by omega) (by omega)
    · exact covered_n9_45_384 (by omega) (by omega)

theorem all_n9_46 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![46]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_46_0 (by omega) (by omega)
    · exact covered_n9_46_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_46_256 (by omega) (by omega)
    · exact covered_n9_46_384 (by omega) (by omega)

theorem all_n9_47 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![47]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_47_0 (by omega) (by omega)
    · exact covered_n9_47_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_47_256 (by omega) (by omega)
    · exact covered_n9_47_384 (by omega) (by omega)

theorem all_n9_48 (k : Nat) (hk : k<512) :
    ∃w,check catalogue ((extend catalogue[9]![48]!) k) w=true := by
  by_cases split2 : k<256
  · by_cases split4 : k<128
    · exact covered_n9_48_0 (by omega) (by omega)
    · exact covered_n9_48_128 (by omega) (by omega)
  · by_cases split4 : k<384
    · exact covered_n9_48_256 (by omega) (by omega)
    · exact covered_n9_48_384 (by omega) (by omega)

theorem extend_n9 (i k : Nat) (hi : i<49) (hk : k<512) :
    ∃ w,check catalogue (extend catalogue[9]![i]! k) w=true := by
  by_cases split2 : i<24
  · by_cases split4 : i<12
    · by_cases split6 : i<6
      · by_cases split8 : i<3
        · by_cases split10 : i<1
          · have eq : i=0 := by omega
            subst i
            exact all_n9_0 k hk
          · by_cases split12 : i<2
            · have eq : i=1 := by omega
              subst i
              exact all_n9_1 k hk
            · have eq : i=2 := by omega
              subst i
              exact all_n9_2 k hk
        · by_cases split10 : i<4
          · have eq : i=3 := by omega
            subst i
            exact all_n9_3 k hk
          · by_cases split12 : i<5
            · have eq : i=4 := by omega
              subst i
              exact all_n9_4 k hk
            · have eq : i=5 := by omega
              subst i
              exact all_n9_5 k hk
      · by_cases split8 : i<9
        · by_cases split10 : i<7
          · have eq : i=6 := by omega
            subst i
            exact all_n9_6 k hk
          · by_cases split12 : i<8
            · have eq : i=7 := by omega
              subst i
              exact all_n9_7 k hk
            · have eq : i=8 := by omega
              subst i
              exact all_n9_8 k hk
        · by_cases split10 : i<10
          · have eq : i=9 := by omega
            subst i
            exact all_n9_9 k hk
          · by_cases split12 : i<11
            · have eq : i=10 := by omega
              subst i
              exact all_n9_10 k hk
            · have eq : i=11 := by omega
              subst i
              exact all_n9_11 k hk
    · by_cases split6 : i<18
      · by_cases split8 : i<15
        · by_cases split10 : i<13
          · have eq : i=12 := by omega
            subst i
            exact all_n9_12 k hk
          · by_cases split12 : i<14
            · have eq : i=13 := by omega
              subst i
              exact all_n9_13 k hk
            · have eq : i=14 := by omega
              subst i
              exact all_n9_14 k hk
        · by_cases split10 : i<16
          · have eq : i=15 := by omega
            subst i
            exact all_n9_15 k hk
          · by_cases split12 : i<17
            · have eq : i=16 := by omega
              subst i
              exact all_n9_16 k hk
            · have eq : i=17 := by omega
              subst i
              exact all_n9_17 k hk
      · by_cases split8 : i<21
        · by_cases split10 : i<19
          · have eq : i=18 := by omega
            subst i
            exact all_n9_18 k hk
          · by_cases split12 : i<20
            · have eq : i=19 := by omega
              subst i
              exact all_n9_19 k hk
            · have eq : i=20 := by omega
              subst i
              exact all_n9_20 k hk
        · by_cases split10 : i<22
          · have eq : i=21 := by omega
            subst i
            exact all_n9_21 k hk
          · by_cases split12 : i<23
            · have eq : i=22 := by omega
              subst i
              exact all_n9_22 k hk
            · have eq : i=23 := by omega
              subst i
              exact all_n9_23 k hk
  · by_cases split4 : i<36
    · by_cases split6 : i<30
      · by_cases split8 : i<27
        · by_cases split10 : i<25
          · have eq : i=24 := by omega
            subst i
            exact all_n9_24 k hk
          · by_cases split12 : i<26
            · have eq : i=25 := by omega
              subst i
              exact all_n9_25 k hk
            · have eq : i=26 := by omega
              subst i
              exact all_n9_26 k hk
        · by_cases split10 : i<28
          · have eq : i=27 := by omega
            subst i
            exact all_n9_27 k hk
          · by_cases split12 : i<29
            · have eq : i=28 := by omega
              subst i
              exact all_n9_28 k hk
            · have eq : i=29 := by omega
              subst i
              exact all_n9_29 k hk
      · by_cases split8 : i<33
        · by_cases split10 : i<31
          · have eq : i=30 := by omega
            subst i
            exact all_n9_30 k hk
          · by_cases split12 : i<32
            · have eq : i=31 := by omega
              subst i
              exact all_n9_31 k hk
            · have eq : i=32 := by omega
              subst i
              exact all_n9_32 k hk
        · by_cases split10 : i<34
          · have eq : i=33 := by omega
            subst i
            exact all_n9_33 k hk
          · by_cases split12 : i<35
            · have eq : i=34 := by omega
              subst i
              exact all_n9_34 k hk
            · have eq : i=35 := by omega
              subst i
              exact all_n9_35 k hk
    · by_cases split6 : i<42
      · by_cases split8 : i<39
        · by_cases split10 : i<37
          · have eq : i=36 := by omega
            subst i
            exact all_n9_36 k hk
          · by_cases split12 : i<38
            · have eq : i=37 := by omega
              subst i
              exact all_n9_37 k hk
            · have eq : i=38 := by omega
              subst i
              exact all_n9_38 k hk
        · by_cases split10 : i<40
          · have eq : i=39 := by omega
            subst i
            exact all_n9_39 k hk
          · by_cases split12 : i<41
            · have eq : i=40 := by omega
              subst i
              exact all_n9_40 k hk
            · have eq : i=41 := by omega
              subst i
              exact all_n9_41 k hk
      · by_cases split8 : i<45
        · by_cases split10 : i<43
          · have eq : i=42 := by omega
            subst i
            exact all_n9_42 k hk
          · by_cases split12 : i<44
            · have eq : i=43 := by omega
              subst i
              exact all_n9_43 k hk
            · have eq : i=44 := by omega
              subst i
              exact all_n9_44 k hk
        · by_cases split10 : i<47
          · by_cases split12 : i<46
            · have eq : i=45 := by omega
              subst i
              exact all_n9_45 k hk
            · have eq : i=46 := by omega
              subst i
              exact all_n9_46 k hk
          · by_cases split12 : i<48
            · have eq : i=47 := by omega
              subst i
              exact all_n9_47 k hk
            · have eq : i=48 := by omega
              subst i
              exact all_n9_48 k hk

end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.extend_n9
