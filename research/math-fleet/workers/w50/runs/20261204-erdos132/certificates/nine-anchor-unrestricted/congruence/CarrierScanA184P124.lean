import CarrierMotionTables

namespace Erdos132.EuclideanCarrier.A184P124
open Data
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000

def test (i j : Nat) := row shape184 shape124 7 moves124 i j
def level (j : Nat) := (List.range j).all fun i => test i j

private theorem level0 : level 0=true := by
  simp only [level,show List.range 0 = [] from rfl,List.all_cons,List.all_nil,Bool.true_and]

private theorem pair0_1 : test 0 1=true := by decide +kernel
private theorem level1 : level 1=true := by
  simp only [level,show List.range 1 = [0] from rfl,List.all_cons,List.all_nil,pair0_1,Bool.true_and]

private theorem pair0_2 : test 0 2=true := by decide +kernel
private theorem pair1_2 : test 1 2=true := by decide +kernel
private theorem level2 : level 2=true := by
  simp only [level,show List.range 2 = [0,1] from rfl,List.all_cons,List.all_nil,pair0_2,pair1_2,Bool.true_and]

private theorem pair0_3 : test 0 3=true := by decide +kernel
private theorem pair1_3 : test 1 3=true := by decide +kernel
private theorem pair2_3 : test 2 3=true := by decide +kernel
private theorem level3 : level 3=true := by
  simp only [level,show List.range 3 = [0,1,2] from rfl,List.all_cons,List.all_nil,pair0_3,pair1_3,pair2_3,Bool.true_and]

private theorem pair0_4 : test 0 4=true := by decide +kernel
private theorem pair1_4 : test 1 4=true := by decide +kernel
private theorem pair2_4 : test 2 4=true := by decide +kernel
private theorem pair3_4 : test 3 4=true := by decide +kernel
private theorem level4 : level 4=true := by
  simp only [level,show List.range 4 = [0,1,2,3] from rfl,List.all_cons,List.all_nil,pair0_4,pair1_4,pair2_4,pair3_4,Bool.true_and]

private theorem pair0_5 : test 0 5=true := by decide +kernel
private theorem pair1_5 : test 1 5=true := by decide +kernel
private theorem pair2_5 : test 2 5=true := by decide +kernel
private theorem pair3_5 : test 3 5=true := by decide +kernel
private theorem pair4_5 : test 4 5=true := by decide +kernel
private theorem level5 : level 5=true := by
  simp only [level,show List.range 5 = [0,1,2,3,4] from rfl,List.all_cons,List.all_nil,pair0_5,pair1_5,pair2_5,pair3_5,pair4_5,Bool.true_and]

private theorem pair0_6 : test 0 6=true := by decide +kernel
private theorem pair1_6 : test 1 6=true := by decide +kernel
private theorem pair2_6 : test 2 6=true := by decide +kernel
private theorem pair3_6 : test 3 6=true := by decide +kernel
private theorem pair4_6 : test 4 6=true := by decide +kernel
private theorem pair5_6 : test 5 6=true := by decide +kernel
private theorem level6 : level 6=true := by
  simp only [level,show List.range 6 = [0,1,2,3,4,5] from rfl,List.all_cons,List.all_nil,pair0_6,pair1_6,pair2_6,pair3_6,pair4_6,pair5_6,Bool.true_and]

private theorem pair0_7 : test 0 7=true := by decide +kernel
private theorem pair1_7 : test 1 7=true := by decide +kernel
private theorem pair2_7 : test 2 7=true := by decide +kernel
private theorem pair3_7 : test 3 7=true := by decide +kernel
private theorem pair4_7 : test 4 7=true := by decide +kernel
private theorem pair5_7 : test 5 7=true := by decide +kernel
private theorem pair6_7 : test 6 7=true := by decide +kernel
private theorem level7 : level 7=true := by
  simp only [level,show List.range 7 = [0,1,2,3,4,5,6] from rfl,List.all_cons,List.all_nil,pair0_7,pair1_7,pair2_7,pair3_7,pair4_7,pair5_7,pair6_7,Bool.true_and]

private theorem pair0_8 : test 0 8=true := by decide +kernel
private theorem pair1_8 : test 1 8=true := by decide +kernel
private theorem pair2_8 : test 2 8=true := by decide +kernel
private theorem pair3_8 : test 3 8=true := by decide +kernel
private theorem pair4_8 : test 4 8=true := by decide +kernel
private theorem pair5_8 : test 5 8=true := by decide +kernel
private theorem pair6_8 : test 6 8=true := by decide +kernel
private theorem pair7_8 : test 7 8=true := by decide +kernel
private theorem level8 : level 8=true := by
  simp only [level,show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,List.all_cons,List.all_nil,pair0_8,pair1_8,pair2_8,pair3_8,pair4_8,pair5_8,pair6_8,pair7_8,Bool.true_and]

private theorem pair0_9 : test 0 9=true := by decide +kernel
private theorem pair1_9 : test 1 9=true := by decide +kernel
private theorem pair2_9 : test 2 9=true := by decide +kernel
private theorem pair3_9 : test 3 9=true := by decide +kernel
private theorem pair4_9 : test 4 9=true := by decide +kernel
private theorem pair5_9 : test 5 9=true := by decide +kernel
private theorem pair6_9 : test 6 9=true := by decide +kernel
private theorem pair7_9 : test 7 9=true := by decide +kernel
private theorem pair8_9 : test 8 9=true := by decide +kernel
private theorem level9 : level 9=true := by
  simp only [level,show List.range 9 = [0,1,2,3,4,5,6,7,8] from rfl,List.all_cons,List.all_nil,pair0_9,pair1_9,pair2_9,pair3_9,pair4_9,pair5_9,pair6_9,pair7_9,pair8_9,Bool.true_and]

private theorem pair0_10 : test 0 10=true := by decide +kernel
private theorem pair1_10 : test 1 10=true := by decide +kernel
private theorem pair2_10 : test 2 10=true := by decide +kernel
private theorem pair3_10 : test 3 10=true := by decide +kernel
private theorem pair4_10 : test 4 10=true := by decide +kernel
private theorem pair5_10 : test 5 10=true := by decide +kernel
private theorem pair6_10 : test 6 10=true := by decide +kernel
private theorem pair7_10 : test 7 10=true := by decide +kernel
private theorem pair8_10 : test 8 10=true := by decide +kernel
private theorem pair9_10 : test 9 10=true := by decide +kernel
private theorem level10 : level 10=true := by
  simp only [level,show List.range 10 = [0,1,2,3,4,5,6,7,8,9] from rfl,List.all_cons,List.all_nil,pair0_10,pair1_10,pair2_10,pair3_10,pair4_10,pair5_10,pair6_10,pair7_10,pair8_10,pair9_10,Bool.true_and]

private theorem pair0_11 : test 0 11=true := by decide +kernel
private theorem pair1_11 : test 1 11=true := by decide +kernel
private theorem pair2_11 : test 2 11=true := by decide +kernel
private theorem pair3_11 : test 3 11=true := by decide +kernel
private theorem pair4_11 : test 4 11=true := by decide +kernel
private theorem pair5_11 : test 5 11=true := by decide +kernel
private theorem pair6_11 : test 6 11=true := by decide +kernel
private theorem pair7_11 : test 7 11=true := by decide +kernel
private theorem pair8_11 : test 8 11=true := by decide +kernel
private theorem pair9_11 : test 9 11=true := by decide +kernel
private theorem pair10_11 : test 10 11=true := by decide +kernel
private theorem level11 : level 11=true := by
  simp only [level,show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] from rfl,List.all_cons,List.all_nil,pair0_11,pair1_11,pair2_11,pair3_11,pair4_11,pair5_11,pair6_11,pair7_11,pair8_11,pair9_11,pair10_11,Bool.true_and]

private theorem pair0_12 : test 0 12=true := by decide +kernel
private theorem pair1_12 : test 1 12=true := by decide +kernel
private theorem pair2_12 : test 2 12=true := by decide +kernel
private theorem pair3_12 : test 3 12=true := by decide +kernel
private theorem pair4_12 : test 4 12=true := by decide +kernel
private theorem pair5_12 : test 5 12=true := by decide +kernel
private theorem pair6_12 : test 6 12=true := by decide +kernel
private theorem pair7_12 : test 7 12=true := by decide +kernel
private theorem pair8_12 : test 8 12=true := by decide +kernel
private theorem pair9_12 : test 9 12=true := by decide +kernel
private theorem pair10_12 : test 10 12=true := by decide +kernel
private theorem pair11_12 : test 11 12=true := by decide +kernel
private theorem level12 : level 12=true := by
  simp only [level,show List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] from rfl,List.all_cons,List.all_nil,pair0_12,pair1_12,pair2_12,pair3_12,pair4_12,pair5_12,pair6_12,pair7_12,pair8_12,pair9_12,pair10_12,pair11_12,Bool.true_and]

theorem complete_scan : complete shape184 shape124 7 moves124=true := by
  change (List.range 13).all level=true
  simp only [show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] from rfl,List.all_cons,List.all_nil,level0,level1,level2,level3,level4,level5,level6,level7,level8,level9,level10,level11,level12,Bool.true_and]

end Erdos132.EuclideanCarrier.A184P124
#print axioms Erdos132.EuclideanCarrier.A184P124.complete_scan
