import PhysicalDirect_n5_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.PhysicalMinorCertificate

theorem all_n5_0 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![0]!) k) w=true := by
  exact covered_n5_0_0 (by omega) (by omega)

theorem all_n5_1 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![1]!) k) w=true := by
  exact covered_n5_1_0 (by omega) (by omega)

theorem all_n5_2 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![2]!) k) w=true := by
  exact covered_n5_2_0 (by omega) (by omega)

theorem all_n5_3 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![3]!) k) w=true := by
  exact covered_n5_3_0 (by omega) (by omega)

theorem all_n5_4 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![4]!) k) w=true := by
  exact covered_n5_4_0 (by omega) (by omega)

theorem all_n5_5 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![5]!) k) w=true := by
  exact covered_n5_5_0 (by omega) (by omega)

theorem all_n5_6 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![6]!) k) w=true := by
  exact covered_n5_6_0 (by omega) (by omega)

theorem all_n5_7 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![7]!) k) w=true := by
  exact covered_n5_7_0 (by omega) (by omega)

theorem all_n5_8 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![8]!) k) w=true := by
  exact covered_n5_8_0 (by omega) (by omega)

theorem all_n5_9 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![9]!) k) w=true := by
  exact covered_n5_9_0 (by omega) (by omega)

theorem all_n5_10 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![10]!) k) w=true := by
  exact covered_n5_10_0 (by omega) (by omega)

theorem all_n5_11 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![11]!) k) w=true := by
  exact covered_n5_11_0 (by omega) (by omega)

theorem all_n5_12 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![12]!) k) w=true := by
  exact covered_n5_12_0 (by omega) (by omega)

theorem all_n5_13 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![13]!) k) w=true := by
  exact covered_n5_13_0 (by omega) (by omega)

theorem all_n5_14 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![14]!) k) w=true := by
  exact covered_n5_14_0 (by omega) (by omega)

theorem all_n5_15 (k : Nat) (hk : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![15]!) k) w=true := by
  exact covered_n5_15_0 (by omega) (by omega)

theorem extend_n5 (i k : Nat) (hi : i<16) (hk : k<32) :
    ∃ w,check catalogue (extend catalogue[5]![i]! k) w=true := by
  by_cases split2 : i<8
  · by_cases split4 : i<4
    · by_cases split6 : i<2
      · by_cases split8 : i<1
        · have eq : i=0 := by omega
          subst i
          exact all_n5_0 k hk
        · have eq : i=1 := by omega
          subst i
          exact all_n5_1 k hk
      · by_cases split8 : i<3
        · have eq : i=2 := by omega
          subst i
          exact all_n5_2 k hk
        · have eq : i=3 := by omega
          subst i
          exact all_n5_3 k hk
    · by_cases split6 : i<6
      · by_cases split8 : i<5
        · have eq : i=4 := by omega
          subst i
          exact all_n5_4 k hk
        · have eq : i=5 := by omega
          subst i
          exact all_n5_5 k hk
      · by_cases split8 : i<7
        · have eq : i=6 := by omega
          subst i
          exact all_n5_6 k hk
        · have eq : i=7 := by omega
          subst i
          exact all_n5_7 k hk
  · by_cases split4 : i<12
    · by_cases split6 : i<10
      · by_cases split8 : i<9
        · have eq : i=8 := by omega
          subst i
          exact all_n5_8 k hk
        · have eq : i=9 := by omega
          subst i
          exact all_n5_9 k hk
      · by_cases split8 : i<11
        · have eq : i=10 := by omega
          subst i
          exact all_n5_10 k hk
        · have eq : i=11 := by omega
          subst i
          exact all_n5_11 k hk
    · by_cases split6 : i<14
      · by_cases split8 : i<13
        · have eq : i=12 := by omega
          subst i
          exact all_n5_12 k hk
        · have eq : i=13 := by omega
          subst i
          exact all_n5_13 k hk
      · by_cases split8 : i<15
        · have eq : i=14 := by omega
          subst i
          exact all_n5_14 k hk
        · have eq : i=15 := by omega
          subst i
          exact all_n5_15 k hk

end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.extend_n5
