import CarrierMotionTables

namespace Erdos132.EuclideanCarrier.Joint
open Data
set_option maxRecDepth 90000
set_option maxHeartbeats 7500000

private theorem test0 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,0,13104,39312,-52416⟩=true := by decide +kernel
private theorem test1 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,13104,-13104,-26208,39312⟩=true := by decide +kernel
private theorem test2 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-13104,0,65520,13104⟩=true := by decide +kernel
private theorem test3 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-13104,0,52416,39312⟩=true := by decide +kernel
private theorem test4 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,0,-13104,0,52416⟩=true := by decide +kernel
private theorem test5 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,13104,-13104,-13104,13104⟩=true := by decide +kernel
private theorem test6 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,13104,-13104,-39312,26208⟩=true := by decide +kernel
private theorem test7 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,0,13104,52416,-39312⟩=true := by decide +kernel
private theorem test8 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,13104,0,0,-26208⟩=true := by decide +kernel
private theorem test9 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,0,13104,65520,-65520⟩=true := by decide +kernel
private theorem test10 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-13104,13104,78624,-26208⟩=true := by decide +kernel
private theorem test11 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-13104,0,39312,26208⟩=true := by decide +kernel
private theorem test12 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-13104,13104,65520,-13104⟩=true := by decide +kernel
private theorem test13 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,0,13104,52416,-52416⟩=true := by decide +kernel
private theorem test14 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,13104,0,0,-39312⟩=true := by decide +kernel
private theorem test15 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,13104,-13104,-26208,26208⟩=true := by decide +kernel
private theorem test16 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,13104,0,13104,-26208⟩=true := by decide +kernel
private theorem test17 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,0,-13104,-13104,65520⟩=true := by decide +kernel
private theorem test18 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,0,-13104,0,39312⟩=true := by decide +kernel
private theorem test19 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-13104,0,52416,26208⟩=true := by decide +kernel
private theorem test20 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-13104,13104,91728,-26208⟩=true := by decide +kernel
private theorem test21 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,0,-13104,13104,52416⟩=true := by decide +kernel
private theorem test22 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-13104,13104,78624,-39312⟩=true := by decide +kernel
private theorem test23 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,13104,0,-13104,-13104⟩=true := by decide +kernel
private theorem test24 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-8736,17472,78624,-52416⟩=true := by decide +kernel
private theorem test25 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,17472,-8736,-26208,0⟩=true := by decide +kernel
private theorem test26 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-8736,-8736,26208,52416⟩=true := by decide +kernel
private theorem test27 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,4368,-8736,0,26208⟩=true := by decide +kernel
private theorem test28 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,4368,4368,26208,-26208⟩=true := by decide +kernel
private theorem test29 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-8736,4368,52416,0⟩=true := by decide +kernel
private theorem test30 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-4368,8736,52416,-26208⟩=true := by decide +kernel
private theorem test31 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,8736,-4368,0,0⟩=true := by decide +kernel
private theorem test32 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-4368,-4368,26208,26208⟩=true := by decide +kernel
private theorem test33 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,8736,-17472,-26208,52416⟩=true := by decide +kernel
private theorem test34 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,-17472,8736,78624,0⟩=true := by decide +kernel
private theorem test35 : tooLarge shape184 shape124 shape116 19 moves116 ⟨false,8736,8736,26208,-52416⟩=true := by decide +kernel
private theorem test36 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,13104,-13104,-13104,52416⟩=true := by decide +kernel
private theorem test37 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-13104,0,78624,-13104⟩=true := by decide +kernel
private theorem test38 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,0,13104,13104,-39312⟩=true := by decide +kernel
private theorem test39 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-13104,0,91728,-39312⟩=true := by decide +kernel
private theorem test40 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,0,13104,0,-13104⟩=true := by decide +kernel
private theorem test41 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-13104,13104,52416,-52416⟩=true := by decide +kernel
private theorem test42 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,13104,-13104,0,65520⟩=true := by decide +kernel
private theorem test43 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,0,-13104,52416,26208⟩=true := by decide +kernel
private theorem test44 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-13104,0,65520,-26208⟩=true := by decide +kernel
private theorem test45 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,0,13104,-13104,-26208⟩=true := by decide +kernel
private theorem test46 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,13104,-13104,13104,39312⟩=true := by decide +kernel
private theorem test47 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,13104,0,-26208,26208⟩=true := by decide +kernel
private theorem test48 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,13104,-13104,0,52416⟩=true := by decide +kernel
private theorem test49 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,0,-13104,52416,13104⟩=true := by decide +kernel
private theorem test50 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,13104,0,-39312,39312⟩=true := by decide +kernel
private theorem test51 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-13104,13104,39312,-39312⟩=true := by decide +kernel
private theorem test52 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-13104,0,78624,-26208⟩=true := by decide +kernel
private theorem test53 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,0,-13104,65520,26208⟩=true := by decide +kernel
private theorem test54 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,0,13104,0,-26208⟩=true := by decide +kernel
private theorem test55 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,13104,0,-13104,26208⟩=true := by decide +kernel
private theorem test56 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-13104,13104,52416,-65520⟩=true := by decide +kernel
private theorem test57 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-13104,13104,65520,-52416⟩=true := by decide +kernel
private theorem test58 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,13104,0,-26208,13104⟩=true := by decide +kernel
private theorem test59 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,0,-13104,39312,39312⟩=true := by decide +kernel
private theorem test60 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,8736,-17472,26208,52416⟩=true := by decide +kernel
private theorem test61 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-17472,8736,78624,-52416⟩=true := by decide +kernel
private theorem test62 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,8736,8736,-26208,0⟩=true := by decide +kernel
private theorem test63 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-4368,8736,26208,-26208⟩=true := by decide +kernel
private theorem test64 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-4368,-4368,52416,0⟩=true := by decide +kernel
private theorem test65 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,8736,-4368,0,26208⟩=true := by decide +kernel
private theorem test66 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,4368,-8736,26208,26208⟩=true := by decide +kernel
private theorem test67 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-8736,4368,52416,-26208⟩=true := by decide +kernel
private theorem test68 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,4368,4368,0,0⟩=true := by decide +kernel
private theorem test69 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-8736,17472,26208,-52416⟩=true := by decide +kernel
private theorem test70 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,17472,-8736,-26208,52416⟩=true := by decide +kernel
private theorem test71 : tooLarge shape184 shape124 shape116 19 moves116 ⟨true,-8736,-8736,78624,0⟩=true := by decide +kernel

theorem all_joint : moves124.all (tooLarge shape184 shape124 shape116 19 moves116)=true := by
  simp only [moves124,List.all_cons,List.all_nil,test0,test1,test2,test3,test4,test5,test6,test7,test8,test9,test10,test11,test12,test13,test14,test15,test16,test17,test18,test19,test20,test21,test22,test23,test24,test25,test26,test27,test28,test29,test30,test31,test32,test33,test34,test35,test36,test37,test38,test39,test40,test41,test42,test43,test44,test45,test46,test47,test48,test49,test50,test51,test52,test53,test54,test55,test56,test57,test58,test59,test60,test61,test62,test63,test64,test65,test66,test67,test68,test69,test70,test71,Bool.true_and]

end Erdos132.EuclideanCarrier.Joint
#print axioms Erdos132.EuclideanCarrier.Joint.all_joint
