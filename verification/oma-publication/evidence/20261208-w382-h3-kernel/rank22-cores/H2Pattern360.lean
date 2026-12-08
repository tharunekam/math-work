module
prelude
public import H2CoreBounds
import all H3BitmaskDual
import all H3Bank
public section
namespace OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.Pattern360
open OMA.Erdos142P23.FourTermInterval.AffineCover
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option pp.width 1000

def word : Nat := 32676154442786

def node4 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨76,1,4,3,1⟩, ⟨67,2,4,3,1⟩, ⟨77,2,4,3,1⟩, ⟨68,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨71,4,4,3,1⟩, ⟨72,5,4,3,1⟩, ⟨65,6,4,3,1⟩, ⟨71,6,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨10,13,4,3,1⟩, ⟨40,13,4,3,1⟩, ⟨42,14,4,3,1⟩, ⟨43,14,4,3,1⟩, ⟨5,15,4,3,1⟩, ⟨10,15,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨20,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨1,19,4,3,1⟩, ⟨20,20,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨20,22,4,3,1⟩, ⟨10,26,4,3,1⟩]

theorem node4_checked : bitCheck 90 33 bank node4 (77 :: 71 :: 79 :: 83 :: sites word true) (sites word false) = true := by decide +kernel

def node5 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨79,2,4,3,4⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨71,4,4,3,7⟩, ⟨68,5,4,3,7⟩, ⟨35,8,4,3,5⟩, ⟨56,9,4,3,1⟩, ⟨10,13,4,3,12⟩, ⟨43,13,4,3,7⟩, ⟨44,13,4,3,3⟩, ⟨23,14,4,3,7⟩, ⟨25,14,4,3,7⟩, ⟨5,15,4,3,12⟩, ⟨10,15,4,3,12⟩, ⟨42,15,4,3,3⟩, ⟨35,16,4,3,1⟩, ⟨40,16,4,3,4⟩, ⟨1,17,4,3,12⟩, ⟨20,17,4,3,12⟩, ⟨23,17,4,3,7⟩, ⟨25,17,4,3,7⟩, ⟨36,17,4,3,4⟩, ⟨25,18,4,3,12⟩, ⟨1,19,4,3,12⟩, ⟨20,20,4,3,6⟩, ⟨23,20,4,3,12⟩, ⟨18,21,4,3,3⟩, ⟨18,22,4,3,7⟩, ⟨20,22,4,3,7⟩, ⟨20,23,4,3,7⟩, ⟨10,25,4,3,3⟩, ⟨10,26,4,3,4⟩, ⟨35,9,7,5,1⟩, ⟨64,1,24,14,1⟩, ⟨64,1,26,15,4⟩]

theorem node5_checked : bitCheck 90 33 bank node5 (71 :: 79 :: 83 :: sites word true) (77 :: sites word false) = true := by decide +kernel

def node3 : Certificate := .split 77 node4 node5

theorem node3_checked : bitCheck 90 33 bank node3 (71 :: 79 :: 83 :: sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node4_checked, node5_checked⟩

def node7 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨66,1,4,3,1⟩, ⟨77,1,4,3,2⟩, ⟨77,2,4,3,13⟩, ⟨79,2,4,3,2⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨75,4,4,3,15⟩, ⟨64,5,4,3,1⟩, ⟨68,5,4,3,13⟩, ⟨69,5,4,3,13⟩, ⟨67,6,4,3,2⟩, ⟨59,10,4,3,1⟩, ⟨44,12,4,3,1⟩, ⟨10,13,4,3,16⟩, ⟨43,13,4,3,15⟩, ⟨44,13,4,3,15⟩, ⟨23,14,4,3,14⟩, ⟨25,14,4,3,10⟩, ⟨5,15,4,3,16⟩, ⟨10,15,4,3,16⟩, ⟨39,15,4,3,1⟩, ⟨35,16,4,3,2⟩, ⟨37,16,4,3,6⟩, ⟨1,17,4,3,16⟩, ⟨23,17,4,3,1⟩, ⟨25,17,4,3,15⟩, ⟨18,18,4,3,15⟩, ⟨25,18,4,3,16⟩, ⟨1,19,4,3,16⟩, ⟨20,20,4,3,12⟩, ⟨23,20,4,3,16⟩, ⟨23,21,4,3,1⟩, ⟨18,22,4,3,1⟩, ⟨20,22,4,3,14⟩, ⟨20,23,4,3,14⟩, ⟨10,25,4,3,4⟩, ⟨10,26,4,3,15⟩, ⟨64,1,26,15,1⟩]

theorem node7_checked : bitCheck 90 33 bank node7 (69 :: 79 :: 83 :: sites word true) (71 :: sites word false) = true := by decide +kernel

def node8 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨82,1,4,3,3⟩, ⟨77,2,4,3,5⟩, ⟨73,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨75,4,4,3,7⟩, ⟨68,5,4,3,5⟩, ⟨35,8,4,3,3⟩, ⟨56,9,4,3,3⟩, ⟨44,12,4,3,2⟩, ⟨10,13,4,3,8⟩, ⟨40,13,4,3,1⟩, ⟨44,13,4,3,4⟩, ⟨23,14,4,3,5⟩, ⟨25,14,4,3,7⟩, ⟨40,14,4,3,1⟩, ⟨42,14,4,3,4⟩, ⟨5,15,4,3,8⟩, ⟨10,15,4,3,8⟩, ⟨1,17,4,3,8⟩, ⟨23,17,4,3,4⟩, ⟨25,17,4,3,5⟩, ⟨18,18,4,3,7⟩, ⟨25,18,4,3,8⟩, ⟨1,19,4,3,8⟩, ⟨20,20,4,3,4⟩, ⟨23,20,4,3,8⟩, ⟨18,22,4,3,1⟩, ⟨20,22,4,3,7⟩, ⟨20,23,4,3,7⟩, ⟨10,25,4,3,4⟩, ⟨10,26,4,3,7⟩, ⟨77,1,7,5,2⟩, ⟨64,3,7,5,1⟩, ⟨72,1,18,11,1⟩]

theorem node8_checked : bitCheck 90 33 bank node8 (79 :: 83 :: sites word true) (69 :: 71 :: sites word false) = true := by decide +kernel

def node6 : Certificate := .split 69 node7 node8

theorem node6_checked : bitCheck 90 33 bank node6 (79 :: 83 :: sites word true) (71 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node7_checked, node8_checked⟩

def node2 : Certificate := .split 71 node3 node6

theorem node2_checked : bitCheck 90 33 bank node2 (79 :: 83 :: sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node3_checked, node6_checked⟩

def node11 : Certificate := .dual 60 [⟨35,1,12,8,60⟩, ⟨68,1,4,3,7⟩, ⟨69,1,4,3,25⟩, ⟨81,1,4,3,39⟩, ⟨81,2,4,3,4⟩, ⟨35,4,4,3,60⟩, ⟨36,4,4,3,60⟩, ⟨56,5,4,3,7⟩, ⟨59,5,4,3,7⟩, ⟨68,5,4,3,46⟩, ⟨73,5,4,3,7⟩, ⟨59,6,4,3,53⟩, ⟨35,8,4,3,46⟩, ⟨35,8,7,5,14⟩, ⟨10,13,4,3,60⟩, ⟨43,13,4,3,14⟩, ⟨25,14,4,3,39⟩, ⟨5,15,4,3,60⟩, ⟨10,15,4,3,60⟩, ⟨42,15,4,3,28⟩, ⟨44,15,4,3,14⟩, ⟨1,17,4,3,60⟩, ⟨20,17,4,3,60⟩, ⟨23,17,4,3,32⟩, ⟨25,17,4,3,53⟩, ⟨36,17,4,3,21⟩, ⟨1,19,4,3,60⟩, ⟨18,19,4,3,39⟩, ⟨23,19,4,3,53⟩, ⟨23,20,4,3,60⟩, ⟨18,21,4,3,11⟩, ⟨18,22,4,3,14⟩, ⟨20,22,4,3,53⟩, ⟨20,23,4,3,46⟩, ⟨10,25,4,3,49⟩, ⟨10,26,4,3,46⟩, ⟨65,1,24,14,7⟩]

theorem node11_checked : bitCheck 90 33 bank node11 (71 :: 59 :: 83 :: sites word true) (79 :: sites word false) = true := by decide +kernel

def node13 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨81,1,4,3,1⟩, ⟨81,2,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨59,5,4,3,1⟩, ⟨68,5,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨10,13,4,3,1⟩, ⟨44,13,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨5,15,4,3,1⟩, ⟨10,15,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨25,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨20,19,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨20,23,4,3,1⟩, ⟨10,26,4,3,1⟩]

theorem node13_checked : bitCheck 90 33 bank node13 (81 :: 59 :: 83 :: sites word true) (71 :: 79 :: sites word false) = true := by decide +kernel

def node14 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨64,2,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨56,4,4,3,1⟩, ⟨59,5,4,3,4⟩, ⟨68,5,4,3,2⟩, ⟨72,5,4,3,4⟩, ⟨73,5,4,3,4⟩, ⟨35,8,4,3,5⟩, ⟨35,8,7,5,1⟩, ⟨10,13,4,3,6⟩, ⟨44,13,4,3,4⟩, ⟨25,14,4,3,5⟩, ⟨40,14,4,3,2⟩, ⟨5,15,4,3,6⟩, ⟨10,15,4,3,6⟩, ⟨39,15,4,3,2⟩, ⟨1,17,4,3,6⟩, ⟨23,17,4,3,2⟩, ⟨25,17,4,3,6⟩, ⟨36,17,4,3,1⟩, ⟨18,18,4,3,2⟩, ⟨1,19,4,3,4⟩, ⟨18,19,4,3,5⟩, ⟨20,19,4,3,2⟩, ⟨23,19,4,3,6⟩, ⟨23,20,4,3,6⟩, ⟨23,21,4,3,6⟩, ⟨18,22,4,3,4⟩, ⟨20,23,4,3,5⟩, ⟨10,25,4,3,5⟩, ⟨10,26,4,3,2⟩]

theorem node14_checked : bitCheck 90 33 bank node14 (59 :: 83 :: sites word true) (81 :: 71 :: 79 :: sites word false) = true := by decide +kernel

def node12 : Certificate := .split 81 node13 node14

theorem node12_checked : bitCheck 90 33 bank node12 (59 :: 83 :: sites word true) (71 :: 79 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node13_checked, node14_checked⟩

def node10 : Certificate := .split 71 node11 node12

theorem node10_checked : bitCheck 90 33 bank node10 (59 :: 83 :: sites word true) (79 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node11_checked, node12_checked⟩

def node16 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨73,4,4,3,1⟩, ⟨39,5,4,3,2⟩, ⟨73,5,4,3,1⟩, ⟨43,11,4,3,2⟩, ⟨40,14,4,3,2⟩, ⟨5,15,4,3,2⟩, ⟨10,15,4,3,2⟩, ⟨39,15,4,3,2⟩, ⟨35,16,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨20,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨36,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨1,19,4,3,1⟩, ⟨18,19,4,3,2⟩, ⟨20,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,1⟩, ⟨20,22,4,3,2⟩, ⟨20,23,4,3,2⟩, ⟨10,25,4,3,1⟩, ⟨10,26,4,3,1⟩]

theorem node16_checked : bitCheck 90 33 bank node16 (54 :: 83 :: sites word true) (59 :: 79 :: sites word false) = true := by decide +kernel

def node19 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨69,1,4,3,3⟩, ⟨75,1,4,3,3⟩, ⟨81,2,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨70,4,4,3,3⟩, ⟨68,5,4,3,3⟩, ⟨35,9,4,3,1⟩, ⟨10,13,4,3,4⟩, ⟨44,13,4,3,4⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,1⟩, ⟨42,14,4,3,3⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨35,16,4,3,2⟩, ⟨1,17,4,3,4⟩, ⟨36,17,4,3,2⟩, ⟨1,19,4,3,4⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,3⟩, ⟨23,20,4,3,4⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,1⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,3⟩, ⟨10,25,4,3,2⟩, ⟨10,26,4,3,3⟩, ⟨64,1,26,15,1⟩]

theorem node19_checked : bitCheck 90 33 bank node19 (70 :: 78 :: 83 :: sites word true) (54 :: 59 :: 79 :: sites word false) = true := by decide +kernel

def node20 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨75,1,4,3,2⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨61,5,4,3,1⟩, ⟨68,5,4,3,3⟩, ⟨66,6,4,3,1⟩, ⟨71,6,4,3,1⟩, ⟨64,7,4,3,1⟩, ⟨10,13,4,3,4⟩, ⟨43,13,4,3,3⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,4⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨42,15,4,3,1⟩, ⟨1,17,4,3,4⟩, ⟨23,17,4,3,3⟩, ⟨1,19,4,3,4⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,3⟩, ⟨23,20,4,3,4⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,2⟩, ⟨10,25,4,3,2⟩, ⟨10,26,4,3,3⟩, ⟨68,1,22,13,1⟩]

theorem node20_checked : bitCheck 90 33 bank node20 (78 :: 83 :: sites word true) (70 :: 54 :: 59 :: 79 :: sites word false) = true := by decide +kernel

def node18 : Certificate := .split 70 node19 node20

theorem node18_checked : bitCheck 90 33 bank node18 (78 :: 83 :: sites word true) (54 :: 59 :: 79 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node19_checked, node20_checked⟩

def node21 : Certificate := .dual 240 [⟨35,1,12,8,240⟩, ⟨81,1,4,3,18⟩, ⟨68,3,4,3,65⟩, ⟨35,4,4,3,240⟩, ⟨36,4,4,3,240⟩, ⟨64,4,4,3,69⟩, ⟨69,4,4,3,35⟩, ⟨61,5,4,3,69⟩, ⟨72,5,4,3,16⟩, ⟨71,6,4,3,14⟩, ⟨61,7,4,3,4⟩, ⟨53,8,4,3,18⟩, ⟨60,8,4,3,10⟩, ⟨10,13,4,3,126⟩, ⟨43,13,4,3,96⟩, ⟨44,13,4,3,94⟩, ⟨23,14,4,3,203⟩, ⟨25,14,4,3,167⟩, ⟨5,15,4,3,240⟩, ⟨10,15,4,3,240⟩, ⟨42,15,4,3,63⟩, ⟨35,16,4,3,37⟩, ⟨1,17,4,3,240⟩, ⟨23,17,4,3,83⟩, ⟨36,17,4,3,55⟩, ⟨1,19,4,3,240⟩, ⟨18,19,4,3,144⟩, ⟨23,19,4,3,148⟩, ⟨23,20,4,3,240⟩, ⟨18,21,4,3,96⟩, ⟨18,22,4,3,106⟩, ⟨20,22,4,3,134⟩, ⟨20,23,4,3,134⟩, ⟨1,24,4,3,114⟩, ⟨10,25,4,3,134⟩, ⟨10,26,4,3,134⟩, ⟨82,1,7,5,14⟩, ⟨68,1,22,13,55⟩, ⟨64,1,26,15,37⟩]

theorem node21_checked : bitCheck 90 33 bank node21 (83 :: sites word true) (78 :: 54 :: 59 :: 79 :: sites word false) = true := by decide +kernel

def node17 : Certificate := .split 78 node18 node21

theorem node17_checked : bitCheck 90 33 bank node17 (83 :: sites word true) (54 :: 59 :: 79 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node18_checked, node21_checked⟩

def node15 : Certificate := .split 54 node16 node17

theorem node15_checked : bitCheck 90 33 bank node15 (83 :: sites word true) (59 :: 79 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node16_checked, node17_checked⟩

def node9 : Certificate := .split 59 node10 node15

theorem node9_checked : bitCheck 90 33 bank node9 (83 :: sites word true) (79 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node10_checked, node15_checked⟩

def node1 : Certificate := .split 79 node2 node9

theorem node1_checked : bitCheck 90 33 bank node1 (83 :: sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node2_checked, node9_checked⟩

def node24 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨67,1,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨77,4,4,3,2⟩, ⟨69,6,4,3,1⟩, ⟨35,8,4,3,3⟩, ⟨54,8,4,3,2⟩, ⟨35,9,4,3,6⟩, ⟨57,10,4,3,1⟩, ⟨40,11,4,3,3⟩, ⟨56,11,4,3,1⟩, ⟨44,12,4,3,2⟩, ⟨10,13,4,3,6⟩, ⟨43,13,4,3,1⟩, ⟨5,15,4,3,6⟩, ⟨10,15,4,3,6⟩, ⟨42,15,4,3,2⟩, ⟨1,17,4,3,6⟩, ⟨20,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨25,17,4,3,3⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,6⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,3⟩, ⟨23,21,4,3,3⟩, ⟨18,22,4,3,6⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,3⟩, ⟨10,25,4,3,6⟩, ⟨10,26,4,3,6⟩, ⟨62,1,20,12,1⟩, ⟨61,1,22,13,2⟩]

theorem node24_checked : bitCheck 90 33 bank node24 (62 :: 85 :: sites word true) (83 :: sites word false) = true := by decide +kernel

def node28 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨85,1,4,3,13⟩, ⟨67,3,4,3,3⟩, ⟨75,3,4,3,3⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨61,4,4,3,6⟩, ⟨73,4,4,3,10⟩, ⟨63,5,4,3,9⟩, ⟨70,6,4,3,2⟩, ⟨61,7,4,3,6⟩, ⟨64,7,4,3,14⟩, ⟨35,8,4,3,6⟩, ⟨61,8,4,3,5⟩, ⟨25,12,4,3,16⟩, ⟨23,14,4,3,10⟩, ⟨25,14,4,3,12⟩, ⟨42,14,4,3,10⟩, ⟨43,14,4,3,1⟩, ⟨5,15,4,3,16⟩, ⟨10,15,4,3,16⟩, ⟨37,16,4,3,4⟩, ⟨1,17,4,3,16⟩, ⟨20,17,4,3,1⟩, ⟨23,17,4,3,15⟩, ⟨25,17,4,3,10⟩, ⟨18,18,4,3,15⟩, ⟨25,18,4,3,15⟩, ⟨1,19,4,3,16⟩, ⟨18,19,4,3,6⟩, ⟨23,19,4,3,15⟩, ⟨25,19,4,3,7⟩, ⟨20,22,4,3,2⟩, ⟨20,23,4,3,16⟩, ⟨10,25,4,3,16⟩, ⟨67,1,22,13,1⟩]

theorem node28_checked : bitCheck 90 33 bank node28 (73 :: 78 :: 61 :: 85 :: sites word true) (62 :: 83 :: sites word false) = true := by decide +kernel

def node29 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨67,1,4,3,1⟩, ⟨85,1,4,3,4⟩, ⟨66,2,4,3,1⟩, ⟨75,3,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨77,4,4,3,2⟩, ⟨64,7,4,3,4⟩, ⟨61,8,4,3,2⟩, ⟨25,12,4,3,4⟩, ⟨42,12,4,3,1⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,3⟩, ⟨42,14,4,3,2⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨20,16,4,3,2⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨23,17,4,3,4⟩, ⟨25,17,4,3,4⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,4⟩, ⟨1,19,4,3,4⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,4⟩, ⟨20,23,4,3,2⟩, ⟨10,25,4,3,4⟩]

theorem node29_checked : bitCheck 90 33 bank node29 (78 :: 61 :: 85 :: sites word true) (73 :: 62 :: 83 :: sites word false) = true := by decide +kernel

def node27 : Certificate := .split 73 node28 node29

theorem node27_checked : bitCheck 90 33 bank node27 (78 :: 61 :: 85 :: sites word true) (62 :: 83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node28_checked, node29_checked⟩

def node30 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨84,1,4,3,3⟩, ⟨85,1,4,3,1⟩, ⟨68,2,4,3,1⟩, ⟨61,3,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨64,4,4,3,2⟩, ⟨73,4,4,3,2⟩, ⟨54,7,4,3,1⟩, ⟨35,8,4,3,2⟩, ⟨25,12,4,3,4⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,1⟩, ⟨43,14,4,3,1⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨37,16,4,3,2⟩, ⟨1,17,4,3,4⟩, ⟨23,17,4,3,3⟩, ⟨25,17,4,3,2⟩, ⟨37,17,4,3,3⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,4⟩, ⟨1,19,4,3,4⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,4⟩, ⟨20,23,4,3,4⟩, ⟨10,25,4,3,4⟩, ⟨61,4,7,5,2⟩]

theorem node30_checked : bitCheck 90 33 bank node30 (61 :: 85 :: sites word true) (78 :: 62 :: 83 :: sites word false) = true := by decide +kernel

def node26 : Certificate := .split 78 node27 node30

theorem node26_checked : bitCheck 90 33 bank node26 (61 :: 85 :: sites word true) (62 :: 83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node27_checked, node30_checked⟩

def node32 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,1⟩, ⟨75,2,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨63,5,4,3,1⟩, ⟨70,5,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨42,11,4,3,1⟩, ⟨10,13,4,3,2⟩, ⟨23,14,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨43,14,4,3,1⟩, ⟨5,15,4,3,2⟩, ⟨10,15,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨23,17,4,3,1⟩, ⟨25,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨1,19,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨25,19,4,3,1⟩, ⟨20,23,4,3,1⟩, ⟨10,25,4,3,2⟩, ⟨64,1,26,15,1⟩]

theorem node32_checked : bitCheck 90 33 bank node32 (75 :: 85 :: sites word true) (61 :: 62 :: 83 :: sites word false) = true := by decide +kernel

def node33 : Certificate := .dual 40 [⟨35,1,12,8,40⟩, ⟨77,1,4,3,4⟩, ⟨85,1,4,3,9⟩, ⟨78,3,4,3,7⟩, ⟨79,3,4,3,4⟩, ⟨35,4,4,3,40⟩, ⟨36,4,4,3,40⟩, ⟨73,4,4,3,4⟩, ⟨77,4,4,3,16⟩, ⟨63,5,4,3,4⟩, ⟨67,6,4,3,18⟩, ⟨64,7,4,3,9⟩, ⟨35,8,4,3,13⟩, ⟨57,10,4,3,2⟩, ⟨42,12,4,3,3⟩, ⟨44,12,4,3,23⟩, ⟨10,13,4,3,40⟩, ⟨23,14,4,3,27⟩, ⟨25,14,4,3,7⟩, ⟨42,14,4,3,17⟩, ⟨43,14,4,3,11⟩, ⟨5,15,4,3,40⟩, ⟨10,15,4,3,40⟩, ⟨39,15,4,3,3⟩, ⟨37,16,4,3,24⟩, ⟨1,17,4,3,40⟩, ⟨20,17,4,3,7⟩, ⟨23,17,4,3,27⟩, ⟨25,17,4,3,27⟩, ⟨36,17,4,3,9⟩, ⟨18,18,4,3,27⟩, ⟨1,19,4,3,40⟩, ⟨25,19,4,3,23⟩, ⟨20,22,4,3,18⟩, ⟨20,23,4,3,24⟩, ⟨10,25,4,3,40⟩, ⟨63,1,26,15,13⟩]

theorem node33_checked : bitCheck 90 33 bank node33 (85 :: sites word true) (75 :: 61 :: 62 :: 83 :: sites word false) = true := by decide +kernel

def node31 : Certificate := .split 75 node32 node33

theorem node31_checked : bitCheck 90 33 bank node31 (85 :: sites word true) (61 :: 62 :: 83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node32_checked, node33_checked⟩

def node25 : Certificate := .split 61 node26 node31

theorem node25_checked : bitCheck 90 33 bank node25 (85 :: sites word true) (62 :: 83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node26_checked, node31_checked⟩

def node23 : Certificate := .split 62 node24 node25

theorem node23_checked : bitCheck 90 33 bank node23 (85 :: sites word true) (83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node24_checked, node25_checked⟩

def node36 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨67,2,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨56,6,4,3,1⟩, ⟨35,7,4,3,3⟩, ⟨56,7,4,3,1⟩, ⟨66,7,4,3,1⟩, ⟨57,10,4,3,2⟩, ⟨56,11,4,3,2⟩, ⟨42,12,4,3,1⟩, ⟨44,12,4,3,2⟩, ⟨43,13,4,3,1⟩, ⟨23,14,4,3,3⟩, ⟨25,14,4,3,3⟩, ⟨42,14,4,3,2⟩, ⟨5,15,4,3,3⟩, ⟨10,15,4,3,3⟩, ⟨40,16,4,3,2⟩, ⟨1,17,4,3,3⟩, ⟨20,17,4,3,1⟩, ⟨23,17,4,3,2⟩, ⟨25,17,4,3,3⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,3⟩, ⟨18,19,4,3,3⟩, ⟨25,19,4,3,2⟩, ⟨18,21,4,3,3⟩, ⟨18,22,4,3,1⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,1⟩, ⟨10,26,4,3,1⟩]

theorem node36_checked : bitCheck 90 33 bank node36 (67 :: 56 :: sites word true) (85 :: 83 :: sites word false) = true := by decide +kernel

def node37 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨65,4,4,3,1⟩, ⟨63,5,4,3,1⟩, ⟨35,7,4,3,3⟩, ⟨35,9,4,3,2⟩, ⟨60,9,4,3,1⟩, ⟨40,11,4,3,1⟩, ⟨44,12,4,3,2⟩, ⟨43,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨42,14,4,3,2⟩, ⟨5,15,4,3,3⟩, ⟨10,15,4,3,3⟩, ⟨40,16,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨20,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨25,17,4,3,3⟩, ⟨36,17,4,3,1⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,1⟩, ⟨18,19,4,3,3⟩, ⟨20,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,3⟩]

theorem node37_checked : bitCheck 90 33 bank node37 (56 :: sites word true) (67 :: 85 :: 83 :: sites word false) = true := by decide +kernel

def node35 : Certificate := .split 67 node36 node37

theorem node35_checked : bitCheck 90 33 bank node35 (56 :: sites word true) (85 :: 83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node36_checked, node37_checked⟩

def node39 : Certificate := .dual 40 [⟨35,1,12,8,40⟩, ⟨67,1,4,3,1⟩, ⟨68,1,4,3,8⟩, ⟨77,1,4,3,8⟩, ⟨73,2,4,3,17⟩, ⟨75,3,4,3,8⟩, ⟨35,4,4,3,40⟩, ⟨36,4,4,3,40⟩, ⟨63,5,4,3,8⟩, ⟨35,8,4,3,13⟩, ⟨59,10,4,3,2⟩, ⟨10,13,4,3,40⟩, ⟨23,14,4,3,27⟩, ⟨25,14,4,3,24⟩, ⟨5,15,4,3,40⟩, ⟨10,15,4,3,40⟩, ⟨39,15,4,3,14⟩, ⟨42,15,4,3,15⟩, ⟨20,16,4,3,8⟩, ⟨1,17,4,3,32⟩, ⟨20,17,4,3,17⟩, ⟨23,17,4,3,25⟩, ⟨25,17,4,3,25⟩, ⟨36,17,4,3,16⟩, ⟨18,18,4,3,10⟩, ⟨25,18,4,3,40⟩, ⟨1,19,4,3,40⟩, ⟨25,19,4,3,31⟩, ⟨20,20,4,3,18⟩, ⟨18,21,4,3,22⟩, ⟨23,21,4,3,2⟩, ⟨18,22,4,3,9⟩, ⟨20,22,4,3,29⟩, ⟨20,23,4,3,29⟩, ⟨10,26,4,3,31⟩, ⟨67,1,14,9,4⟩, ⟨64,1,16,10,1⟩, ⟨63,1,18,11,1⟩, ⟨64,1,26,15,9⟩]

theorem node39_checked : bitCheck 90 33 bank node39 (79 :: sites word true) (56 :: 85 :: 83 :: sites word false) = true := by decide +kernel

def node41 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨67,1,4,3,1⟩, ⟨86,1,4,3,2⟩, ⟨64,3,4,3,3⟩, ⟨75,3,4,3,1⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨63,5,4,3,1⟩, ⟨61,7,4,3,3⟩, ⟨35,8,4,3,6⟩, ⟨57,10,4,3,4⟩, ⟨10,13,4,3,10⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,10⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨39,15,4,3,3⟩, ⟨42,15,4,3,2⟩, ⟨1,17,4,3,10⟩, ⟨20,17,4,3,4⟩, ⟨23,17,4,3,4⟩, ⟨25,17,4,3,4⟩, ⟨18,18,4,3,2⟩, ⟨1,19,4,3,10⟩, ⟨23,19,4,3,7⟩, ⟨25,19,4,3,7⟩, ⟨20,20,4,3,3⟩, ⟨18,21,4,3,7⟩, ⟨23,21,4,3,3⟩, ⟨18,22,4,3,3⟩, ⟨20,22,4,3,4⟩, ⟨20,23,4,3,8⟩, ⟨10,26,4,3,8⟩, ⟨67,1,12,8,4⟩, ⟨63,1,16,10,2⟩]

theorem node41_checked : bitCheck 90 33 bank node41 (67 :: sites word true) (79 :: 56 :: 85 :: 83 :: sites word false) = true := by decide +kernel

def node42 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨68,1,4,3,1⟩, ⟨71,2,4,3,2⟩, ⟨69,3,4,3,1⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨63,5,4,3,1⟩, ⟨53,8,4,3,1⟩, ⟨10,13,4,3,3⟩, ⟨23,14,4,3,3⟩, ⟨40,14,4,3,1⟩, ⟨5,15,4,3,3⟩, ⟨10,15,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨25,17,4,3,3⟩, ⟨36,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨1,19,4,3,3⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨20,20,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,2⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,3⟩, ⟨10,26,4,3,3⟩]

theorem node42_checked : bitCheck 90 33 bank node42 (sites word true) (67 :: 79 :: 56 :: 85 :: 83 :: sites word false) = true := by decide +kernel

def node40 : Certificate := .split 67 node41 node42

theorem node40_checked : bitCheck 90 33 bank node40 (sites word true) (79 :: 56 :: 85 :: 83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node41_checked, node42_checked⟩

def node38 : Certificate := .split 79 node39 node40

theorem node38_checked : bitCheck 90 33 bank node38 (sites word true) (56 :: 85 :: 83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node39_checked, node40_checked⟩

def node34 : Certificate := .split 56 node35 node38

theorem node34_checked : bitCheck 90 33 bank node34 (sites word true) (85 :: 83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node35_checked, node38_checked⟩

def node22 : Certificate := .split 85 node23 node34

theorem node22_checked : bitCheck 90 33 bank node22 (sites word true) (83 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node23_checked, node34_checked⟩

def node0 : Certificate := .split 83 node1 node22

theorem node0_checked : bitCheck 90 33 bank node0 (sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node1_checked, node22_checked⟩

theorem right_upper {s : Nat → Bool} (free : Free s 90) (known : Known s word) :
    count s 45 45 ≤ 18 :=
  right_of_verified_cover (word := word) (weight := 15) (goal := 18) (proof := node0)
    (by decide +kernel) node0_checked free known

end OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.Pattern360
set_option pp.width 1000
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.Pattern360.node0_checked
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.Pattern360.right_upper
