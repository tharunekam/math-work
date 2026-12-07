prelude
import NineQuartetCensus

namespace Erdos132.NineQuartetCensus.ExtremalCore289
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

def row289 : Table :=
  ⟨6,10,[0x6523463442143302100,0x4226334612331405400,0x2140234344122433041,0x6004336412441320352,0x3254646332414102300,0x4413322024214013443,0x2432043314420441213,0x312233444402114234,0x3134320224044244131,0x1221111140444422422,0x3343402204241231414,0x7631155021243034364,0x1347150521033266443,0x1461705501234243336,0x5645071141320363234,0x5360517131422344063,0x3006464342313150422,0x4003643632134420125,0x435511731302436246],[3,8,6,7,11,1],[328704,201264,0x1033101,0x2023101,0x1024200,0x1014201,0x1032201,0x112221,0x121221,0x2022201],
    [0x83b41da0ed0762881440a2107683b41d8a2051032841da0ed07632841da0ed07683b41da0ec5102881940ca05102881440a20510,0x1081940a2107683b41d8ca051029841da0ed07683b0840ca05103281440ca02102881440a205103281440a2053032841da0ed076,0x83b41da0ec65028819420ed07683b41d84206502881940a206501081440a205102881940a2051032814c20ed0761081440a21076,0x32841d8a2051083b0840ca031083b084042065028808404206502880840ca05103281440a6107683b0840a2051083b0840ca0510,0x83b41d8a2051083b41d8a2051083b41da0ed07683b14420ed07683b41da0ec51028841da0ec51083b1440a2107683b19420ed076,0x10841d8ca051083b1940a2107683b14c0a2051083b41d8a2051083b08420ec51028808420ec65028841d8ca051083b41d8ca1076,0xa2051028808420ec6501881440a2107683b144062107610841d8a20510]⟩

private def short (l k : Nat) := (List.range k).all fun j => (List.range j).all fun i => row289.good i j k l
private def level (l : Nat) := (List.range l).all (short l)

private theorem level0 : level 0=true := by
  simp only [level,show List.range 0 = [] from rfl,List.all_cons,List.all_nil,Bool.true_and]

private theorem pair1_0 : short 1 0=true := by decide +kernel
private theorem level1 : level 1=true := by
  simp only [level,show List.range 1 = [0] from rfl,List.all_cons,List.all_nil,pair1_0,Bool.true_and]

private theorem pair2_0 : short 2 0=true := by decide +kernel
private theorem pair2_1 : short 2 1=true := by decide +kernel
private theorem level2 : level 2=true := by
  simp only [level,show List.range 2 = [0,1] from rfl,List.all_cons,List.all_nil,pair2_0,pair2_1,Bool.true_and]

private theorem pair3_0 : short 3 0=true := by decide +kernel
private theorem pair3_1 : short 3 1=true := by decide +kernel
private theorem pair3_2 : short 3 2=true := by decide +kernel
private theorem level3 : level 3=true := by
  simp only [level,show List.range 3 = [0,1,2] from rfl,List.all_cons,List.all_nil,pair3_0,pair3_1,pair3_2,Bool.true_and]

private theorem pair4_0 : short 4 0=true := by decide +kernel
private theorem pair4_1 : short 4 1=true := by decide +kernel
private theorem pair4_2 : short 4 2=true := by decide +kernel
private theorem pair4_3 : short 4 3=true := by decide +kernel
private theorem level4 : level 4=true := by
  simp only [level,show List.range 4 = [0,1,2,3] from rfl,List.all_cons,List.all_nil,pair4_0,pair4_1,pair4_2,pair4_3,Bool.true_and]

private theorem pair5_0 : short 5 0=true := by decide +kernel
private theorem pair5_1 : short 5 1=true := by decide +kernel
private theorem pair5_2 : short 5 2=true := by decide +kernel
private theorem pair5_3 : short 5 3=true := by decide +kernel
private theorem pair5_4 : short 5 4=true := by decide +kernel
private theorem level5 : level 5=true := by
  simp only [level,show List.range 5 = [0,1,2,3,4] from rfl,List.all_cons,List.all_nil,pair5_0,pair5_1,pair5_2,pair5_3,pair5_4,Bool.true_and]

private theorem pair6_0 : short 6 0=true := by decide +kernel
private theorem pair6_1 : short 6 1=true := by decide +kernel
private theorem pair6_2 : short 6 2=true := by decide +kernel
private theorem pair6_3 : short 6 3=true := by decide +kernel
private theorem pair6_4 : short 6 4=true := by decide +kernel
private theorem pair6_5 : short 6 5=true := by decide +kernel
private theorem level6 : level 6=true := by
  simp only [level,show List.range 6 = [0,1,2,3,4,5] from rfl,List.all_cons,List.all_nil,pair6_0,pair6_1,pair6_2,pair6_3,pair6_4,pair6_5,Bool.true_and]

private theorem pair7_0 : short 7 0=true := by decide +kernel
private theorem pair7_1 : short 7 1=true := by decide +kernel
private theorem pair7_2 : short 7 2=true := by decide +kernel
private theorem pair7_3 : short 7 3=true := by decide +kernel
private theorem pair7_4 : short 7 4=true := by decide +kernel
private theorem pair7_5 : short 7 5=true := by decide +kernel
private theorem pair7_6 : short 7 6=true := by decide +kernel
private theorem level7 : level 7=true := by
  simp only [level,show List.range 7 = [0,1,2,3,4,5,6] from rfl,List.all_cons,List.all_nil,pair7_0,pair7_1,pair7_2,pair7_3,pair7_4,pair7_5,pair7_6,Bool.true_and]

private theorem pair8_0 : short 8 0=true := by decide +kernel
private theorem pair8_1 : short 8 1=true := by decide +kernel
private theorem pair8_2 : short 8 2=true := by decide +kernel
private theorem pair8_3 : short 8 3=true := by decide +kernel
private theorem pair8_4 : short 8 4=true := by decide +kernel
private theorem pair8_5 : short 8 5=true := by decide +kernel
private theorem pair8_6 : short 8 6=true := by decide +kernel
private theorem pair8_7 : short 8 7=true := by decide +kernel
private theorem level8 : level 8=true := by
  simp only [level,show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,List.all_cons,List.all_nil,pair8_0,pair8_1,pair8_2,pair8_3,pair8_4,pair8_5,pair8_6,pair8_7,Bool.true_and]

private theorem pair9_0 : short 9 0=true := by decide +kernel
private theorem pair9_1 : short 9 1=true := by decide +kernel
private theorem pair9_2 : short 9 2=true := by decide +kernel
private theorem pair9_3 : short 9 3=true := by decide +kernel
private theorem pair9_4 : short 9 4=true := by decide +kernel
private theorem pair9_5 : short 9 5=true := by decide +kernel
private theorem pair9_6 : short 9 6=true := by decide +kernel
private theorem pair9_7 : short 9 7=true := by decide +kernel
private theorem pair9_8 : short 9 8=true := by decide +kernel
private theorem level9 : level 9=true := by
  simp only [level,show List.range 9 = [0,1,2,3,4,5,6,7,8] from rfl,List.all_cons,List.all_nil,pair9_0,pair9_1,pair9_2,pair9_3,pair9_4,pair9_5,pair9_6,pair9_7,pair9_8,Bool.true_and]

theorem all_quartets : row289.checked=true := by
  change (List.range 10).all level=true
  simp only [show List.range 10 = [0,1,2,3,4,5,6,7,8,9] from rfl,List.all_cons,List.all_nil,level0,level1,level2,level3,level4,level5,level6,level7,level8,level9,Bool.true_and]

end Erdos132.NineQuartetCensus.ExtremalCore289
#print axioms Erdos132.NineQuartetCensus.ExtremalCore289.all_quartets
