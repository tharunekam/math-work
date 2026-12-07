import PhysicalMinorWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.PhysicalMinorCertificate

def words_n5_0_0 : Array Nat := #[508400,508400,53381,53517,508400,508400,508400,508400,508400,508400,508400,508400,409698,409698,508400,508400,114955,70765,508400,508400,508400,508400,34045,3389,508400,508400,21757,317,508400,508400,508400,508400]

theorem grade_n5_0_0 : segment catalogue (extend catalogue[5]![0]!) 0 words_n5_0_0=true := by decide +kernel

theorem covered_n5_0_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![0]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_0_0 lo (by change k<0+32; omega)

def words_n5_1_0 : Array Nat := #[307237,508400,508400,853,10437,508400,508400,57730,9413,508400,508400,90498,360475,508400,508400,57730,9437,508400,508400,861,5357,508400,508400,57730,2285,508400,508400,90498,360475,508400,508400,481]

theorem grade_n5_1_0 : segment catalogue (extend catalogue[5]![1]!) 0 words_n5_1_0=true := by decide +kernel

theorem covered_n5_1_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![1]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_1_0 lo (by change k<0+32; omega)

def words_n5_2_0 : Array Nat := #[307221,508400,508400,125013,10429,508400,508400,325,2229,508400,508400,90498,360475,508400,508400,90498,9421,508400,508400,123781,5349,508400,508400,333,2245,508400,508400,90498,360475,508400,508400,90498]

theorem grade_n5_2_0 : segment catalogue (extend catalogue[5]![2]!) 0 words_n5_2_0=true := by decide +kernel

theorem covered_n5_2_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![2]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_2_0 lo (by change k<0+32; omega)

def words_n5_3_0 : Array Nat := #[307229,508400,508400,147549,5293,508400,508400,185429,2221,508400,508400,123989,360475,508400,508400,341,9429,508400,508400,147557,5309,508400,508400,184709,2237,508400,508400,123269,360475,508400,508400,349]

theorem grade_n5_3_0 : segment catalogue (extend catalogue[5]![3]!) 0 words_n5_3_0=true := by decide +kernel

theorem covered_n5_3_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![3]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_3_0 lo (by change k<0+32; omega)

def words_n5_4_0 : Array Nat := #[307253,322949,508400,508400,508400,508400,55461,57730,49277,76109,508400,508400,508400,508400,2301,57730,49389,76125,508400,508400,508400,508400,773,57730,311490,311490,508400,508400,508400,508400,465,465]

theorem grade_n5_4_0 : segment catalogue (extend catalogue[5]![4]!) 0 words_n5_4_0=true := by decide +kernel

theorem covered_n5_4_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![4]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_4_0 lo (by change k<0+32; omega)

def words_n5_5_0 : Array Nat := #[307245,323669,508400,508400,508400,508400,458802,458802,49269,76101,508400,508400,508400,508400,757,57730,49381,76117,508400,508400,508400,508400,33957,57730,311490,311490,508400,508400,508400,508400,765,57730]

theorem grade_n5_5_0 : segment catalogue (extend catalogue[5]![5]!) 0 words_n5_5_0=true := by decide +kernel

theorem covered_n5_5_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![5]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_5_0 lo (by change k<0+32; omega)

def words_n5_6_0 : Array Nat := #[307213,508400,508400,508400,9365,71325,9373,508400,111301,508400,508400,508400,508400,63141,508400,508400,49349,508400,508400,508400,508400,508400,677,508400,2173,508400,508400,301,508400,508400,508400,508400]

theorem grade_n5_6_0 : segment catalogue (extend catalogue[5]![6]!) 0 words_n5_6_0=true := by decide +kernel

theorem covered_n5_6_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![6]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_6_0 lo (by change k<0+32; omega)

def words_n5_7_0 : Array Nat := #[307205,508400,508400,309,508400,108117,34389,508400,111293,508400,508400,508400,508400,68253,508400,508400,49341,508400,508400,508400,508400,508400,3741,508400,2165,508400,508400,508400,2181,508400,508400,508400]

theorem grade_n5_7_0 : segment catalogue (extend catalogue[5]![7]!) 0 words_n5_7_0=true := by decide +kernel

theorem covered_n5_7_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![7]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_7_0 lo (by change k<0+32; omega)

def words_n5_8_0 : Array Nat := #[508400,229651,229643,16669,508400,508400,508400,30997,508400,508400,508400,18709,8293,508400,508400,245869,508400,508400,508400,15637,5221,508400,508400,184429,2149,508400,508400,122989,508400,481,481,481]

theorem grade_n5_8_0 : segment catalogue (extend catalogue[5]![8]!) 0 words_n5_8_0=true := by decide +kernel

theorem covered_n5_8_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![8]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_8_0 lo (by change k<0+32; omega)

def words_n5_9_0 : Array Nat := #[307261,324253,508400,508400,508400,508400,49445,357,508400,508400,426066,426066,508400,508400,508400,508400,508400,508400,508400,508400,344226,344226,508400,508400,49485,457,508400,508400,508400,508400,2365,457]

theorem grade_n5_9_0 : segment catalogue (extend catalogue[5]![9]!) 0 words_n5_9_0=true := by decide +kernel

theorem covered_n5_9_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![9]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_9_0 lo (by change k<0+32; omega)

def words_n5_10_0 : Array Nat := #[508400,508400,508400,303429,508400,238917,508400,508400,508400,508400,174405,508400,508400,106765,42253,508400,508400,508400,508400,155917,111941,508400,26893,508400,49477,76045,508400,508400,508400,508400,508400,508400]

theorem grade_n5_10_0 : segment catalogue (extend catalogue[5]![10]!) 0 words_n5_10_0=true := by decide +kernel

theorem covered_n5_10_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![10]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_10_0 lo (by change k<0+32; omega)

def words_n5_11_0 : Array Nat := #[508400,508400,508400,508400,508400,508400,313453,508400,508400,322669,508400,508400,508400,508400,508400,365,508400,237917,173405,508400,111965,508400,433,433,49501,457,508400,457,508400,457,433,508400]

theorem grade_n5_11_0 : segment catalogue (extend catalogue[5]![11]!) 0 words_n5_11_0=true := by decide +kernel

theorem covered_n5_11_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![11]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_11_0 lo (by change k<0+32; omega)

def words_n5_12_0 : Array Nat := #[508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,9517,71997,9533,373,508400,508400,508400,508400,344226,344226,433,433,303298,457,303298,457,508400,508400,508400,508400]

theorem grade_n5_12_0 : segment catalogue (extend catalogue[5]![12]!) 0 words_n5_12_0=true := by decide +kernel

theorem covered_n5_12_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![12]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_12_0 lo (by change k<0+32; omega)

def words_n5_13_0 : Array Nat := #[307269,355061,311973,458778,308901,458794,458802,458778,508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,508400,286914,2413,303298,14709,286914,2421,369,369]

theorem grade_n5_13_0 : segment catalogue (extend catalogue[5]![13]!) 0 words_n5_13_0=true := by decide +kernel

theorem covered_n5_13_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![13]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_13_0 lo (by change k<0+32; omega)

def words_n5_14_0 : Array Nat := #[307277,339709,338685,360474,308989,327997,315709,242037,307965,324925,312637,180597,286818,113013,51573,381,307461,360586,360594,360474,286882,425,433,425,286914,457,465,457,286818,425,433,425]

theorem grade_n5_14_0 : segment catalogue (extend catalogue[5]![14]!) 0 words_n5_14_0=true := by decide +kernel

theorem covered_n5_14_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![14]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_14_0 lo (by change k<0+32; omega)

def words_n5_15_0 : Array Nat := #[508400,508400,508400,508400,508400,508400,508400,24845,180491,2837,508400,13605,508400,1317,46325,508400,508400,237909,22917,508400,10629,508400,433,433,508400,621,508400,508400,508400,508400,508400,433]

theorem grade_n5_15_0 : segment catalogue (extend catalogue[5]![15]!) 0 words_n5_15_0=true := by decide +kernel

theorem covered_n5_15_0 {k : Nat} (lo : 0≤k) (hi : k<32) :
    ∃w,check catalogue ((extend catalogue[5]![15]!) k) w=true :=
  segment_witness _ _ _ _ grade_n5_15_0 lo (by change k<0+32; omega)

end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_0_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_1_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_2_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_3_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_4_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_5_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_6_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_7_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_8_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_9_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_10_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_11_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_12_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_13_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_14_0
#print axioms Erdos132.PhysicalMinorCertificate.covered_n5_15_0
