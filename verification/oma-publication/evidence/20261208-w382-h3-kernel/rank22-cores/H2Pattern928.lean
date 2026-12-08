module
prelude
public import H2CoreBounds
import all H3BitmaskDual
import all H3Bank
public section
namespace OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.H2Pattern928
open OMA.Erdos142P23.FourTermInterval.AffineCover
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option pp.width 1000

def word : Nat := 32676153393410

def node4 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,1⟩, ⟨70,2,4,3,2⟩, ⟨81,2,4,3,1⟩, ⟨68,3,4,3,1⟩, ⟨71,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨62,4,4,3,2⟩, ⟨70,4,4,3,2⟩, ⟨44,6,4,3,1⟩, ⟨56,6,4,3,1⟩, ⟨37,7,4,3,2⟩, ⟨67,7,4,3,1⟩, ⟨35,8,4,3,2⟩, ⟨35,9,4,3,2⟩, ⟨42,9,4,3,2⟩, ⟨44,10,4,3,2⟩, ⟨40,11,4,3,2⟩, ⟨39,12,4,3,2⟩, ⟨50,12,4,3,1⟩, ⟨23,13,4,3,2⟩, ⟨23,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨35,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨18,22,4,3,2⟩, ⟨8,27,4,3,2⟩]

theorem node4_checked : bitCheck 90 31 bank node4 (62 :: 74 :: 70 :: 51 :: sites word true) (sites word false) = true := by decide +kernel

def node7 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨67,1,4,3,3⟩, ⟨84,1,4,3,6⟩, ⟨86,1,4,3,1⟩, ⟨74,2,4,3,2⟩, ⟨61,3,4,3,5⟩, ⟨67,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨66,4,4,3,8⟩, ⟨70,4,4,3,7⟩, ⟨74,4,4,3,1⟩, ⟨39,5,4,3,5⟩, ⟨37,7,4,3,8⟩, ⟨60,7,4,3,1⟩, ⟨63,7,4,3,2⟩, ⟨64,7,4,3,2⟩, ⟨67,7,4,3,7⟩, ⟨35,8,4,3,8⟩, ⟨63,8,4,3,1⟩, ⟨40,10,4,3,7⟩, ⟨56,11,4,3,7⟩, ⟨39,12,4,3,3⟩, ⟨23,14,4,3,8⟩, ⟨25,14,4,3,8⟩, ⟨36,14,4,3,1⟩, ⟨25,15,4,3,8⟩, ⟨35,16,4,3,8⟩, ⟨1,17,4,3,8⟩, ⟨23,17,4,3,8⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨1,24,4,3,2⟩, ⟨35,7,7,5,1⟩, ⟨67,1,14,9,5⟩]

theorem node7_checked : bitCheck 90 31 bank node7 (67 :: 78 :: 74 :: 70 :: 51 :: sites word true) (62 :: sites word false) = true := by decide +kernel

def node8 : Certificate := .dual 60 [⟨35,1,12,8,60⟩, ⟨86,1,4,3,9⟩, ⟨68,2,4,3,20⟩, ⟨74,2,4,3,14⟩, ⟨35,4,4,3,60⟩, ⟨36,4,4,3,60⟩, ⟨66,4,4,3,60⟩, ⟨70,4,4,3,9⟩, ⟨74,4,4,3,11⟩, ⟨39,5,4,3,6⟩, ⟨73,5,4,3,3⟩, ⟨37,7,4,3,60⟩, ⟨35,8,4,3,60⟩, ⟨40,10,4,3,40⟩, ⟨43,10,4,3,17⟩, ⟨44,10,4,3,46⟩, ⟨25,12,4,3,34⟩, ⟨37,13,4,3,6⟩, ⟨23,14,4,3,60⟩, ⟨36,14,4,3,14⟩, ⟨42,14,4,3,20⟩, ⟨25,15,4,3,60⟩, ⟨37,16,4,3,20⟩, ⟨1,17,4,3,60⟩, ⟨23,17,4,3,60⟩, ⟨36,17,4,3,11⟩, ⟨37,17,4,3,9⟩, ⟨25,18,4,3,20⟩, ⟨35,18,4,3,11⟩, ⟨18,19,4,3,20⟩, ⟨23,19,4,3,6⟩, ⟨23,20,4,3,17⟩, ⟨18,21,4,3,20⟩, ⟨35,7,7,5,20⟩, ⟨68,1,22,13,40⟩]

theorem node8_checked : bitCheck 90 31 bank node8 (78 :: 74 :: 70 :: 51 :: sites word true) (67 :: 62 :: sites word false) = true := by decide +kernel

def node6 : Certificate := .split 67 node7 node8

theorem node6_checked : bitCheck 90 31 bank node6 (78 :: 74 :: 70 :: 51 :: sites word true) (62 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node7_checked, node8_checked⟩

def node11 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨85,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨70,2,4,3,2⟩, ⟨70,3,4,3,1⟩, ⟨71,3,4,3,2⟩, ⟨80,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨67,6,4,3,2⟩, ⟨35,7,4,3,3⟩, ⟨37,7,4,3,3⟩, ⟨56,7,4,3,1⟩, ⟨35,8,4,3,3⟩, ⟨40,10,4,3,3⟩, ⟨44,10,4,3,3⟩, ⟨44,12,4,3,3⟩, ⟨43,13,4,3,3⟩, ⟨23,14,4,3,3⟩, ⟨25,14,4,3,1⟩, ⟨42,14,4,3,3⟩, ⟨25,15,4,3,3⟩, ⟨36,15,4,3,3⟩, ⟨40,16,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨36,17,4,3,1⟩, ⟨35,18,4,3,1⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,3⟩, ⟨23,20,4,3,2⟩]

theorem node11_checked : bitCheck 90 31 bank node11 (80 :: 56 :: 74 :: 70 :: 51 :: sites word true) (78 :: 62 :: sites word false) = true := by decide +kernel

def node12 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨85,1,4,3,2⟩, ⟨86,1,4,3,1⟩, ⟨68,2,4,3,3⟩, ⟨67,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨73,4,4,3,1⟩, ⟨35,7,4,3,4⟩, ⟨37,7,4,3,4⟩, ⟨56,7,4,3,3⟩, ⟨35,8,4,3,4⟩, ⟨40,10,4,3,4⟩, ⟨44,10,4,3,4⟩, ⟨56,10,4,3,1⟩, ⟨43,13,4,3,3⟩, ⟨23,14,4,3,4⟩, ⟨42,14,4,3,4⟩, ⟨25,15,4,3,4⟩, ⟨36,15,4,3,2⟩, ⟨35,16,4,3,3⟩, ⟨1,17,4,3,4⟩, ⟨23,17,4,3,4⟩, ⟨36,17,4,3,1⟩, ⟨25,18,4,3,3⟩, ⟨35,18,4,3,3⟩, ⟨18,19,4,3,4⟩, ⟨23,20,4,3,1⟩, ⟨68,1,7,5,1⟩, ⟨70,3,7,5,1⟩, ⟨51,5,7,5,1⟩]

theorem node12_checked : bitCheck 90 31 bank node12 (56 :: 74 :: 70 :: 51 :: sites word true) (80 :: 78 :: 62 :: sites word false) = true := by decide +kernel

def node10 : Certificate := .split 80 node11 node12

theorem node10_checked : bitCheck 90 31 bank node10 (56 :: 74 :: 70 :: 51 :: sites word true) (78 :: 62 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node11_checked, node12_checked⟩

def node14 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨67,1,4,3,1⟩, ⟨70,2,4,3,2⟩, ⟨71,3,4,3,4⟩, ⟨74,3,4,3,1⟩, ⟨80,3,4,3,1⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨76,4,4,3,2⟩, ⟨39,5,4,3,5⟩, ⟨64,5,4,3,2⟩, ⟨70,5,4,3,5⟩, ⟨74,5,4,3,3⟩, ⟨68,6,4,3,4⟩, ⟨37,7,4,3,10⟩, ⟨35,8,4,3,10⟩, ⟨64,8,4,3,3⟩, ⟨42,9,4,3,2⟩, ⟨40,10,4,3,8⟩, ⟨44,10,4,3,5⟩, ⟨37,13,4,3,2⟩, ⟨23,14,4,3,10⟩, ⟨25,14,4,3,4⟩, ⟨25,15,4,3,10⟩, ⟨36,15,4,3,5⟩, ⟨1,17,4,3,10⟩, ⟨23,17,4,3,10⟩, ⟨36,17,4,3,5⟩, ⟨35,18,4,3,1⟩, ⟨23,19,4,3,10⟩, ⟨25,19,4,3,5⟩, ⟨23,20,4,3,3⟩, ⟨1,24,4,3,5⟩, ⟨66,1,24,14,5⟩]

theorem node14_checked : bitCheck 90 31 bank node14 (80 :: 74 :: 70 :: 51 :: sites word true) (56 :: 78 :: 62 :: sites word false) = true := by decide +kernel

def node17 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,2⟩, ⟨64,2,4,3,1⟩, ⟨68,2,4,3,1⟩, ⟨70,2,4,3,1⟩, ⟨61,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨64,5,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨63,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨40,10,4,3,1⟩, ⟨44,10,4,3,2⟩, ⟨39,12,4,3,2⟩, ⟨37,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨36,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨35,18,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,1⟩, ⟨1,24,4,3,2⟩]

theorem node17_checked : bitCheck 90 31 bank node17 (63 :: 64 :: 74 :: 70 :: 51 :: sites word true) (80 :: 56 :: 78 :: 62 :: sites word false) = true := by decide +kernel

def node18 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨64,2,4,3,4⟩, ⟨70,2,4,3,3⟩, ⟨82,2,4,3,3⟩, ⟨61,3,4,3,3⟩, ⟨68,3,4,3,1⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨77,4,4,3,1⟩, ⟨64,5,4,3,3⟩, ⟨37,7,4,3,10⟩, ⟨35,8,4,3,10⟩, ⟨61,8,4,3,1⟩, ⟨40,10,4,3,10⟩, ⟨44,10,4,3,10⟩, ⟨42,11,4,3,3⟩, ⟨25,12,4,3,7⟩, ⟨23,14,4,3,10⟩, ⟨25,15,4,3,10⟩, ⟨36,15,4,3,2⟩, ⟨35,16,4,3,3⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,10⟩, ⟨23,17,4,3,10⟩, ⟨36,17,4,3,3⟩, ⟨35,18,4,3,2⟩, ⟨1,24,4,3,3⟩, ⟨70,1,20,12,2⟩, ⟨68,1,22,13,1⟩, ⟨66,1,24,14,4⟩]

theorem node18_checked : bitCheck 90 31 bank node18 (64 :: 74 :: 70 :: 51 :: sites word true) (63 :: 80 :: 56 :: 78 :: 62 :: sites word false) = true := by decide +kernel

def node16 : Certificate := .split 63 node17 node18

theorem node16_checked : bitCheck 90 31 bank node16 (64 :: 74 :: 70 :: 51 :: sites word true) (80 :: 56 :: 78 :: 62 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node17_checked, node18_checked⟩

def node19 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨73,1,4,3,3⟩, ⟨74,1,4,3,1⟩, ⟨83,1,4,3,1⟩, ⟨86,1,4,3,3⟩, ⟨70,2,4,3,2⟩, ⟨68,3,4,3,6⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨39,5,4,3,3⟩, ⟨70,6,4,3,1⟩, ⟨37,7,4,3,12⟩, ⟨35,8,4,3,12⟩, ⟨40,10,4,3,12⟩, ⟨25,12,4,3,5⟩, ⟨39,12,4,3,3⟩, ⟨23,14,4,3,12⟩, ⟨25,14,4,3,7⟩, ⟨40,14,4,3,1⟩, ⟨25,15,4,3,12⟩, ⟨36,15,4,3,7⟩, ⟨39,15,4,3,3⟩, ⟨37,16,4,3,3⟩, ⟨1,17,4,3,12⟩, ⟨23,17,4,3,12⟩, ⟨36,17,4,3,1⟩, ⟨18,18,4,3,5⟩, ⟨25,18,4,3,7⟩, ⟨35,18,4,3,1⟩, ⟨25,19,4,3,5⟩, ⟨23,20,4,3,3⟩, ⟨1,24,4,3,4⟩, ⟨83,1,7,5,3⟩, ⟨66,1,24,14,5⟩]

theorem node19_checked : bitCheck 90 31 bank node19 (74 :: 70 :: 51 :: sites word true) (64 :: 80 :: 56 :: 78 :: 62 :: sites word false) = true := by decide +kernel

def node15 : Certificate := .split 64 node16 node19

theorem node15_checked : bitCheck 90 31 bank node15 (74 :: 70 :: 51 :: sites word true) (80 :: 56 :: 78 :: 62 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node16_checked, node19_checked⟩

def node13 : Certificate := .split 80 node14 node15

theorem node13_checked : bitCheck 90 31 bank node13 (74 :: 70 :: 51 :: sites word true) (56 :: 78 :: 62 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node14_checked, node15_checked⟩

def node9 : Certificate := .split 56 node10 node13

theorem node9_checked : bitCheck 90 31 bank node9 (74 :: 70 :: 51 :: sites word true) (78 :: 62 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node10_checked, node13_checked⟩

def node5 : Certificate := .split 78 node6 node9

theorem node5_checked : bitCheck 90 31 bank node5 (74 :: 70 :: 51 :: sites word true) (62 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node6_checked, node9_checked⟩

def node3 : Certificate := .split 62 node4 node5

theorem node3_checked : bitCheck 90 31 bank node3 (74 :: 70 :: 51 :: sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node4_checked, node5_checked⟩

def node23 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨69,1,4,3,3⟩, ⟨66,2,4,3,3⟩, ⟨80,2,4,3,3⟩, ⟨61,3,4,3,3⟩, ⟨72,3,4,3,3⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨67,5,4,3,3⟩, ⟨70,6,4,3,1⟩, ⟨35,7,4,3,2⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,3⟩, ⟨40,10,4,3,3⟩, ⟨23,14,4,3,3⟩, ⟨25,14,4,3,3⟩, ⟨25,15,4,3,3⟩, ⟨37,15,4,3,3⟩, ⟨42,15,4,3,3⟩, ⟨35,16,4,3,3⟩, ⟨40,16,4,3,1⟩, ⟨18,18,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,3⟩, ⟨67,3,7,5,2⟩]

theorem node23_checked : bitCheck 90 31 bank node23 (72 :: 67 :: 82 :: 70 :: 51 :: sites word true) (74 :: sites word false) = true := by decide +kernel

def node25 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨78,2,4,3,1⟩, ⟨82,2,4,3,1⟩, ⟨61,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨39,5,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨37,7,4,3,2⟩, ⟨68,7,4,3,1⟩, ⟨35,8,4,3,2⟩, ⟨40,10,4,3,1⟩, ⟨57,10,4,3,1⟩, ⟨49,11,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨36,15,4,3,1⟩, ⟨37,15,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨35,16,4,3,1⟩, ⟨25,19,4,3,2⟩, ⟨18,22,4,3,2⟩, ⟨67,3,7,5,1⟩, ⟨66,1,24,14,1⟩]

theorem node25_checked : bitCheck 90 31 bank node25 (84 :: 67 :: 82 :: 70 :: 51 :: sites word true) (72 :: 74 :: sites word false) = true := by decide +kernel

def node26 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨67,1,4,3,7⟩, ⟨77,1,4,3,1⟩, ⟨85,1,4,3,3⟩, ⟨86,1,4,3,4⟩, ⟨61,3,4,3,1⟩, ⟨64,3,4,3,4⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨67,4,4,3,2⟩, ⟨39,5,4,3,7⟩, ⟨70,6,4,3,4⟩, ⟨35,7,4,3,2⟩, ⟨37,7,4,3,12⟩, ⟨35,8,4,3,12⟩, ⟨62,8,4,3,4⟩, ⟨42,9,4,3,5⟩, ⟨40,10,4,3,5⟩, ⟨57,10,4,3,5⟩, ⟨49,11,4,3,2⟩, ⟨23,14,4,3,11⟩, ⟨25,14,4,3,12⟩, ⟨40,14,4,3,5⟩, ⟨25,15,4,3,12⟩, ⟨36,15,4,3,12⟩, ⟨37,15,4,3,12⟩, ⟨35,16,4,3,12⟩, ⟨18,19,4,3,10⟩, ⟨23,19,4,3,11⟩, ⟨25,19,4,3,12⟩, ⟨23,21,4,3,1⟩, ⟨8,27,4,3,8⟩, ⟨67,3,7,5,8⟩, ⟨36,7,7,5,7⟩]

theorem node26_checked : bitCheck 90 31 bank node26 (67 :: 82 :: 70 :: 51 :: sites word true) (84 :: 72 :: 74 :: sites word false) = true := by decide +kernel

def node24 : Certificate := .split 84 node25 node26

theorem node24_checked : bitCheck 90 31 bank node24 (67 :: 82 :: 70 :: 51 :: sites word true) (72 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node25_checked, node26_checked⟩

def node22 : Certificate := .split 72 node23 node24

theorem node22_checked : bitCheck 90 31 bank node22 (67 :: 82 :: 70 :: 51 :: sites word true) (74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node23_checked, node24_checked⟩

def node30 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨75,1,4,3,1⟩, ⟨83,1,4,3,1⟩, ⟨69,3,4,3,1⟩, ⟨79,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨39,5,4,3,2⟩, ⟨70,5,4,3,2⟩, ⟨72,5,4,3,1⟩, ⟨37,6,4,3,2⟩, ⟨64,6,4,3,1⟩, ⟨35,7,4,3,2⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨68,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨42,11,4,3,1⟩, ⟨49,11,4,3,2⟩, ⟨25,12,4,3,2⟩, ⟨39,12,4,3,2⟩, ⟨23,13,4,3,2⟩, ⟨23,14,4,3,2⟩, ⟨36,15,4,3,2⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨1,24,4,3,2⟩]

theorem node30_checked : bitCheck 90 31 bank node30 (49 :: 85 :: 75 :: 82 :: 70 :: 51 :: sites word true) (67 :: 74 :: sites word false) = true := by decide +kernel

def node31 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨75,1,4,3,4⟩, ⟨82,1,4,3,6⟩, ⟨85,1,4,3,5⟩, ⟨71,2,4,3,1⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨70,5,4,3,6⟩, ⟨64,6,4,3,2⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,6⟩, ⟨64,7,4,3,1⟩, ⟨68,7,4,3,6⟩, ⟨35,8,4,3,6⟩, ⟨61,8,4,3,1⟩, ⟨62,8,4,3,1⟩, ⟨42,9,4,3,2⟩, ⟨40,10,4,3,4⟩, ⟨40,11,4,3,5⟩, ⟨42,11,4,3,2⟩, ⟨39,12,4,3,6⟩, ⟨23,14,4,3,6⟩, ⟨43,14,4,3,4⟩, ⟨25,15,4,3,6⟩, ⟨36,15,4,3,6⟩, ⟨37,16,4,3,2⟩, ⟨1,17,4,3,6⟩, ⟨36,17,4,3,1⟩, ⟨18,18,4,3,6⟩, ⟨25,18,4,3,5⟩, ⟨18,19,4,3,6⟩]

theorem node31_checked : bitCheck 90 31 bank node31 (85 :: 75 :: 82 :: 70 :: 51 :: sites word true) (49 :: 67 :: 74 :: sites word false) = true := by decide +kernel

def node29 : Certificate := .split 49 node30 node31

theorem node29_checked : bitCheck 90 31 bank node29 (85 :: 75 :: 82 :: 70 :: 51 :: sites word true) (67 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node30_checked, node31_checked⟩

def node33 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨80,2,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨71,4,4,3,1⟩, ⟨39,5,4,3,1⟩, ⟨72,5,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨70,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨37,7,4,3,1⟩, ⟨68,7,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨42,9,4,3,1⟩, ⟨42,11,4,3,1⟩, ⟨25,12,4,3,1⟩, ⟨39,12,4,3,1⟩, ⟨23,13,4,3,1⟩, ⟨23,14,4,3,1⟩, ⟨36,15,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨1,24,4,3,1⟩]

theorem node33_checked : bitCheck 90 31 bank node33 (49 :: 75 :: 82 :: 70 :: 51 :: sites word true) (85 :: 67 :: 74 :: sites word false) = true := by decide +kernel

def node34 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨71,2,4,3,1⟩, ⟨80,2,4,3,1⟩, ⟨77,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨70,6,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨68,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨42,9,4,3,2⟩, ⟨40,11,4,3,1⟩, ⟨39,12,4,3,2⟩, ⟨44,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨36,14,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨36,15,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨36,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨36,7,7,5,1⟩]

theorem node34_checked : bitCheck 90 31 bank node34 (75 :: 82 :: 70 :: 51 :: sites word true) (49 :: 85 :: 67 :: 74 :: sites word false) = true := by decide +kernel

def node32 : Certificate := .split 49 node33 node34

theorem node32_checked : bitCheck 90 31 bank node32 (75 :: 82 :: 70 :: 51 :: sites word true) (85 :: 67 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node33_checked, node34_checked⟩

def node28 : Certificate := .split 85 node29 node32

theorem node28_checked : bitCheck 90 31 bank node28 (75 :: 82 :: 70 :: 51 :: sites word true) (67 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node29_checked, node32_checked⟩

def node36 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨66,2,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨39,5,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨64,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨37,7,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨42,9,4,3,1⟩, ⟨25,12,4,3,1⟩, ⟨23,13,4,3,1⟩, ⟨23,14,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨35,18,4,3,1⟩, ⟨25,19,4,3,1⟩, ⟨1,24,4,3,1⟩, ⟨77,1,12,8,1⟩]

theorem node36_checked : bitCheck 90 31 bank node36 (49 :: 82 :: 70 :: 51 :: sites word true) (75 :: 67 :: 74 :: sites word false) = true := by decide +kernel

def node38 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨70,1,4,3,2⟩, ⟨82,2,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨51,5,4,3,2⟩, ⟨73,5,4,3,1⟩, ⟨64,6,4,3,2⟩, ⟨70,6,4,3,1⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,3⟩, ⟨61,8,4,3,3⟩, ⟨62,8,4,3,1⟩, ⟨43,9,4,3,3⟩, ⟨40,10,4,3,1⟩, ⟨39,11,4,3,1⟩, ⟨44,13,4,3,2⟩, ⟨23,14,4,3,3⟩, ⟨40,14,4,3,3⟩, ⟨42,14,4,3,1⟩, ⟨25,15,4,3,3⟩, ⟨36,15,4,3,1⟩, ⟨36,17,4,3,3⟩, ⟨25,18,4,3,3⟩, ⟨23,19,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨8,27,4,3,3⟩, ⟨36,7,7,5,1⟩]

theorem node38_checked : bitCheck 90 31 bank node38 (61 :: 82 :: 70 :: 51 :: sites word true) (49 :: 75 :: 67 :: 74 :: sites word false) = true := by decide +kernel

def node39 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨64,2,4,3,1⟩, ⟨66,2,4,3,2⟩, ⟨77,3,4,3,5⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨36,7,4,3,1⟩, ⟨37,7,4,3,6⟩, ⟨35,8,4,3,6⟩, ⟨35,9,4,3,1⟩, ⟨42,9,4,3,4⟩, ⟨43,13,4,3,1⟩, ⟨23,14,4,3,6⟩, ⟨40,14,4,3,3⟩, ⟨42,14,4,3,5⟩, ⟨25,15,4,3,6⟩, ⟨36,15,4,3,3⟩, ⟨1,17,4,3,6⟩, ⟨36,17,4,3,5⟩, ⟨18,18,4,3,3⟩, ⟨25,19,4,3,6⟩, ⟨18,21,4,3,2⟩, ⟨8,27,4,3,5⟩, ⟨70,3,7,5,5⟩, ⟨36,7,7,5,5⟩, ⟨68,1,22,13,1⟩]

theorem node39_checked : bitCheck 90 31 bank node39 (82 :: 70 :: 51 :: sites word true) (61 :: 49 :: 75 :: 67 :: 74 :: sites word false) = true := by decide +kernel

def node37 : Certificate := .split 61 node38 node39

theorem node37_checked : bitCheck 90 31 bank node37 (82 :: 70 :: 51 :: sites word true) (49 :: 75 :: 67 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node38_checked, node39_checked⟩

def node35 : Certificate := .split 49 node36 node37

theorem node35_checked : bitCheck 90 31 bank node35 (82 :: 70 :: 51 :: sites word true) (75 :: 67 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node36_checked, node37_checked⟩

def node27 : Certificate := .split 75 node28 node35

theorem node27_checked : bitCheck 90 31 bank node27 (82 :: 70 :: 51 :: sites word true) (67 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node28_checked, node35_checked⟩

def node21 : Certificate := .split 67 node22 node27

theorem node21_checked : bitCheck 90 31 bank node21 (82 :: 70 :: 51 :: sites word true) (74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node22_checked, node27_checked⟩

def node42 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨86,1,4,3,2⟩, ⟨64,2,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨51,5,4,3,2⟩, ⟨61,5,4,3,2⟩, ⟨66,6,4,3,1⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨61,8,4,3,2⟩, ⟨43,9,4,3,2⟩, ⟨40,10,4,3,2⟩, ⟨40,11,4,3,2⟩, ⟨25,12,4,3,2⟩, ⟨39,12,4,3,2⟩, ⟨42,12,4,3,1⟩, ⟨44,13,4,3,2⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨36,15,4,3,2⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,2⟩, ⟨23,19,4,3,2⟩]

theorem node42_checked : bitCheck 90 31 bank node42 (61 :: 66 :: 70 :: 51 :: sites word true) (82 :: 74 :: sites word false) = true := by decide +kernel

def node45 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨70,1,4,3,1⟩, ⟨75,1,4,3,3⟩, ⟨86,1,4,3,2⟩, ⟨66,2,4,3,3⟩, ⟨66,3,4,3,3⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨67,4,4,3,1⟩, ⟨71,4,4,3,1⟩, ⟨70,5,4,3,3⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,1⟩, ⟨35,8,7,5,2⟩, ⟨57,9,4,3,3⟩, ⟨40,10,4,3,3⟩, ⟨42,11,4,3,2⟩, ⟨39,12,4,3,3⟩, ⟨23,13,4,3,2⟩, ⟨23,14,4,3,3⟩, ⟨25,15,4,3,3⟩, ⟨36,15,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨18,18,4,3,3⟩, ⟨18,19,4,3,3⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node45_checked : bitCheck 90 31 bank node45 (75 :: 72 :: 66 :: 70 :: 51 :: sites word true) (61 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node46 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨69,1,4,3,1⟩, ⟨70,1,4,3,1⟩, ⟨76,1,4,3,1⟩, ⟨84,1,4,3,1⟩, ⟨66,2,4,3,2⟩, ⟨63,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨66,6,4,3,1⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨64,8,4,3,2⟩, ⟨40,10,4,3,2⟩, ⟨56,10,4,3,1⟩, ⟨40,13,4,3,1⟩, ⟨44,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨36,15,4,3,2⟩, ⟨40,15,4,3,1⟩, ⟨42,15,4,3,1⟩, ⟨35,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,2⟩, ⟨35,7,7,5,1⟩]

theorem node46_checked : bitCheck 90 31 bank node46 (72 :: 66 :: 70 :: 51 :: sites word true) (75 :: 61 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node44 : Certificate := .split 75 node45 node46

theorem node44_checked : bitCheck 90 31 bank node44 (72 :: 66 :: 70 :: 51 :: sites word true) (61 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node45_checked, node46_checked⟩

def node48 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨68,1,4,3,6⟩, ⟨85,1,4,3,3⟩, ⟨86,1,4,3,5⟩, ⟨64,2,4,3,11⟩, ⟨77,3,4,3,2⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,24⟩, ⟨70,5,4,3,15⟩, ⟨36,7,4,3,24⟩, ⟨37,7,4,3,24⟩, ⟨66,7,4,3,1⟩, ⟨35,8,4,3,24⟩, ⟨40,10,4,3,24⟩, ⟨56,10,4,3,8⟩, ⟨40,11,4,3,4⟩, ⟨42,12,4,3,5⟩, ⟨37,13,4,3,10⟩, ⟨40,13,4,3,16⟩, ⟨23,14,4,3,24⟩, ⟨36,14,4,3,13⟩, ⟨42,14,4,3,1⟩, ⟨25,15,4,3,24⟩, ⟨36,15,4,3,18⟩, ⟨39,15,4,3,9⟩, ⟨35,16,4,3,16⟩, ⟨1,17,4,3,24⟩, ⟨36,17,4,3,8⟩, ⟨37,17,4,3,9⟩, ⟨18,19,4,3,1⟩, ⟨18,22,4,3,7⟩, ⟨1,24,4,3,10⟩, ⟨8,27,4,3,13⟩, ⟨67,2,7,5,2⟩, ⟨35,7,7,5,14⟩, ⟨66,1,24,14,6⟩]

theorem node48_checked : bitCheck 90 31 bank node48 (50 :: 66 :: 70 :: 51 :: sites word true) (72 :: 61 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node49 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨75,1,4,3,2⟩, ⟨86,1,4,3,7⟩, ⟨64,2,4,3,12⟩, ⟨71,2,4,3,1⟩, ⟨67,3,4,3,2⟩, ⟨70,3,4,3,1⟩, ⟨77,3,4,3,1⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨76,4,4,3,3⟩, ⟨70,5,4,3,3⟩, ⟨37,7,4,3,12⟩, ⟨66,7,4,3,5⟩, ⟨35,8,4,3,12⟩, ⟨42,9,4,3,12⟩, ⟨57,9,4,3,2⟩, ⟨56,10,4,3,4⟩, ⟨39,12,4,3,4⟩, ⟨42,12,4,3,10⟩, ⟨40,13,4,3,11⟩, ⟨44,13,4,3,1⟩, ⟨23,14,4,3,12⟩, ⟨43,14,4,3,9⟩, ⟨25,15,4,3,12⟩, ⟨36,15,4,3,12⟩, ⟨35,16,4,3,10⟩, ⟨1,17,4,3,12⟩, ⟨36,17,4,3,1⟩, ⟨37,17,4,3,2⟩, ⟨18,22,4,3,7⟩, ⟨1,24,4,3,4⟩, ⟨8,27,4,3,5⟩, ⟨35,7,7,5,8⟩]

theorem node49_checked : bitCheck 90 31 bank node49 (66 :: 70 :: 51 :: sites word true) (50 :: 72 :: 61 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node47 : Certificate := .split 50 node48 node49

theorem node47_checked : bitCheck 90 31 bank node47 (66 :: 70 :: 51 :: sites word true) (72 :: 61 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node48_checked, node49_checked⟩

def node43 : Certificate := .split 72 node44 node47

theorem node43_checked : bitCheck 90 31 bank node43 (66 :: 70 :: 51 :: sites word true) (61 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node44_checked, node47_checked⟩

def node41 : Certificate := .split 61 node42 node43

theorem node41_checked : bitCheck 90 31 bank node41 (66 :: 70 :: 51 :: sites word true) (82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node42_checked, node43_checked⟩

def node52 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨67,1,4,3,2⟩, ⟨86,1,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨53,8,4,3,1⟩, ⟨61,8,4,3,1⟩, ⟨42,9,4,3,2⟩, ⟨43,9,4,3,2⟩, ⟨51,10,4,3,2⟩, ⟨40,11,4,3,2⟩, ⟨25,12,4,3,2⟩, ⟨39,12,4,3,2⟩, ⟨44,13,4,3,2⟩, ⟨23,14,4,3,2⟩, ⟨36,14,4,3,2⟩, ⟨42,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨37,16,4,3,1⟩, ⟨25,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨23,19,4,3,2⟩]

theorem node52_checked : bitCheck 90 31 bank node52 (61 :: 69 :: 70 :: 51 :: sites word true) (66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node54 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨68,1,4,3,2⟩, ⟨76,1,4,3,1⟩, ⟨78,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨69,4,4,3,1⟩, ⟨76,4,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨35,9,4,3,2⟩, ⟨42,9,4,3,2⟩, ⟨42,11,4,3,1⟩, ⟨53,11,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨37,16,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨36,17,4,3,1⟩, ⟨18,18,4,3,2⟩, ⟨35,18,4,3,1⟩, ⟨23,20,4,3,2⟩, ⟨1,24,4,3,1⟩]

theorem node54_checked : bitCheck 90 31 bank node54 (53 :: 69 :: 70 :: 51 :: sites word true) (61 :: 66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node56 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨67,1,4,3,2⟩, ⟨85,1,4,3,1⟩, ⟨70,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨69,4,4,3,1⟩, ⟨39,5,4,3,1⟩, ⟨51,6,4,3,2⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨57,7,4,3,1⟩, ⟨35,8,4,3,2⟩, ⟨64,8,4,3,1⟩, ⟨42,9,4,3,2⟩, ⟨44,13,4,3,2⟩, ⟨23,14,4,3,2⟩, ⟨42,14,4,3,1⟩, ⟨43,14,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨42,15,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨35,17,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,2⟩, ⟨75,1,7,5,1⟩]

theorem node56_checked : bitCheck 90 31 bank node56 (57 :: 69 :: 70 :: 51 :: sites word true) (53 :: 61 :: 66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node57 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨67,1,4,3,9⟩, ⟨68,1,4,3,15⟩, ⟨69,1,4,3,3⟩, ⟨78,1,4,3,4⟩, ⟨85,1,4,3,10⟩, ⟨79,2,4,3,3⟩, ⟨70,3,4,3,11⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,24⟩, ⟨69,4,4,3,2⟩, ⟨35,5,4,3,2⟩, ⟨70,5,4,3,6⟩, ⟨69,6,4,3,9⟩, ⟨35,7,4,3,2⟩, ⟨37,7,4,3,24⟩, ⟨35,8,4,3,24⟩, ⟨64,8,4,3,9⟩, ⟨42,9,4,3,24⟩, ⟨37,13,4,3,7⟩, ⟨23,14,4,3,24⟩, ⟨36,14,4,3,15⟩, ⟨42,14,4,3,1⟩, ⟨25,15,4,3,24⟩, ⟨39,15,4,3,18⟩, ⟨35,16,4,3,15⟩, ⟨1,17,4,3,15⟩, ⟨35,17,4,3,9⟩, ⟨18,18,4,3,6⟩, ⟨18,19,4,3,4⟩, ⟨1,24,4,3,5⟩, ⟨8,27,4,3,24⟩, ⟨35,7,7,5,17⟩, ⟨69,1,20,12,5⟩]

theorem node57_checked : bitCheck 90 31 bank node57 (69 :: 70 :: 51 :: sites word true) (57 :: 53 :: 61 :: 66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node55 : Certificate := .split 57 node56 node57

theorem node55_checked : bitCheck 90 31 bank node55 (69 :: 70 :: 51 :: sites word true) (53 :: 61 :: 66 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node56_checked, node57_checked⟩

def node53 : Certificate := .split 53 node54 node55

theorem node53_checked : bitCheck 90 31 bank node53 (69 :: 70 :: 51 :: sites word true) (61 :: 66 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node54_checked, node55_checked⟩

def node51 : Certificate := .split 61 node52 node53

theorem node51_checked : bitCheck 90 31 bank node51 (69 :: 70 :: 51 :: sites word true) (66 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node52_checked, node53_checked⟩

def node60 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨77,1,4,3,2⟩, ⟨83,1,4,3,3⟩, ⟨85,1,4,3,1⟩, ⟨70,3,4,3,3⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨39,5,4,3,3⟩, ⟨63,5,4,3,1⟩, ⟨36,7,4,3,4⟩, ⟨37,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨35,9,4,3,4⟩, ⟨42,11,4,3,3⟩, ⟨39,12,4,3,1⟩, ⟨44,12,4,3,1⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,4⟩, ⟨25,15,4,3,4⟩, ⟨40,16,4,3,2⟩, ⟨1,17,4,3,4⟩, ⟨36,17,4,3,3⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,4⟩, ⟨35,18,4,3,4⟩, ⟨23,20,4,3,1⟩, ⟨18,21,4,3,4⟩, ⟨64,4,7,5,1⟩, ⟨35,7,7,5,1⟩]

theorem node60_checked : bitCheck 90 31 bank node60 (53 :: 79 :: 70 :: 51 :: sites word true) (69 :: 66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node62 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨70,1,4,3,1⟩, ⟨84,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨73,2,4,3,2⟩, ⟨64,3,4,3,3⟩, ⟨70,3,4,3,3⟩, ⟨80,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨63,5,4,3,2⟩, ⟨70,5,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,3⟩, ⟨40,10,4,3,1⟩, ⟨40,11,4,3,3⟩, ⟨44,12,4,3,1⟩, ⟨44,13,4,3,1⟩, ⟨23,14,4,3,3⟩, ⟨42,14,4,3,2⟩, ⟨25,15,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨37,17,4,3,1⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,3⟩, ⟨23,20,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,3⟩, ⟨77,2,7,5,1⟩]

theorem node62_checked : bitCheck 90 31 bank node62 (73 :: 79 :: 70 :: 51 :: sites word true) (53 :: 69 :: 66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node63 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨76,1,4,3,2⟩, ⟨84,1,4,3,2⟩, ⟨85,1,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨67,4,4,3,1⟩, ⟨71,4,4,3,1⟩, ⟨39,5,4,3,2⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨39,12,4,3,2⟩, ⟨44,12,4,3,2⟩, ⟨23,14,4,3,4⟩, ⟨25,15,4,3,4⟩, ⟨35,16,4,3,3⟩, ⟨1,17,4,3,4⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,4⟩, ⟨18,21,4,3,4⟩, ⟨8,27,4,3,4⟩, ⟨64,4,7,5,2⟩, ⟨35,7,7,5,2⟩, ⟨36,7,7,5,2⟩]

theorem node63_checked : bitCheck 90 31 bank node63 (79 :: 70 :: 51 :: sites word true) (73 :: 53 :: 69 :: 66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node61 : Certificate := .split 73 node62 node63

theorem node61_checked : bitCheck 90 31 bank node61 (79 :: 70 :: 51 :: sites word true) (53 :: 69 :: 66 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node62_checked, node63_checked⟩

def node59 : Certificate := .split 53 node60 node61

theorem node59_checked : bitCheck 90 31 bank node59 (79 :: 70 :: 51 :: sites word true) (69 :: 66 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node60_checked, node61_checked⟩

def node65 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨64,4,4,3,1⟩, ⟨39,5,4,3,1⟩, ⟨63,5,4,3,1⟩, ⟨37,7,4,3,2⟩, ⟨63,7,4,3,1⟩, ⟨35,8,4,3,2⟩, ⟨39,12,4,3,2⟩, ⟨37,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,1⟩, ⟨43,14,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨18,18,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,1⟩, ⟨35,7,7,5,1⟩, ⟨36,7,7,5,1⟩]

theorem node65_checked : bitCheck 90 31 bank node65 (63 :: 70 :: 51 :: sites word true) (79 :: 69 :: 66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node67 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨75,1,4,3,5⟩, ⟨85,1,4,3,4⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨77,4,4,3,1⟩, ⟨39,5,4,3,1⟩, ⟨68,5,4,3,2⟩, ⟨70,5,4,3,1⟩, ⟨73,5,4,3,1⟩, ⟨37,7,4,3,6⟩, ⟨36,7,7,5,5⟩, ⟨35,8,4,3,6⟩, ⟨62,8,4,3,2⟩, ⟨40,10,4,3,1⟩, ⟨25,12,4,3,2⟩, ⟨44,12,4,3,1⟩, ⟨44,13,4,3,1⟩, ⟨23,14,4,3,6⟩, ⟨25,14,4,3,4⟩, ⟨42,14,4,3,5⟩, ⟨25,15,4,3,6⟩, ⟨35,16,4,3,2⟩, ⟨1,17,4,3,6⟩, ⟨36,17,4,3,2⟩, ⟨18,18,4,3,5⟩, ⟨35,18,4,3,1⟩, ⟨23,19,4,3,4⟩, ⟨18,21,4,3,5⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,4⟩, ⟨64,4,7,5,1⟩]

theorem node67_checked : bitCheck 90 31 bank node67 (78 :: 70 :: 51 :: sites word true) (63 :: 79 :: 69 :: 66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node68 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,1⟩, ⟨71,2,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨64,4,4,3,2⟩, ⟨77,4,4,3,1⟩, ⟨39,5,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨40,10,4,3,1⟩, ⟨44,13,4,3,1⟩, ⟨23,14,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨42,14,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨35,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨36,17,4,3,1⟩, ⟨37,17,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨18,22,4,3,1⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node68_checked : bitCheck 90 31 bank node68 (70 :: 51 :: sites word true) (78 :: 63 :: 79 :: 69 :: 66 :: 82 :: 74 :: sites word false) = true := by decide +kernel

def node66 : Certificate := .split 78 node67 node68

theorem node66_checked : bitCheck 90 31 bank node66 (70 :: 51 :: sites word true) (63 :: 79 :: 69 :: 66 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node67_checked, node68_checked⟩

def node64 : Certificate := .split 63 node65 node66

theorem node64_checked : bitCheck 90 31 bank node64 (70 :: 51 :: sites word true) (79 :: 69 :: 66 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node65_checked, node66_checked⟩

def node58 : Certificate := .split 79 node59 node64

theorem node58_checked : bitCheck 90 31 bank node58 (70 :: 51 :: sites word true) (69 :: 66 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node59_checked, node64_checked⟩

def node50 : Certificate := .split 69 node51 node58

theorem node50_checked : bitCheck 90 31 bank node50 (70 :: 51 :: sites word true) (66 :: 82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node51_checked, node58_checked⟩

def node40 : Certificate := .split 66 node41 node50

theorem node40_checked : bitCheck 90 31 bank node40 (70 :: 51 :: sites word true) (82 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node41_checked, node50_checked⟩

def node20 : Certificate := .split 82 node21 node40

theorem node20_checked : bitCheck 90 31 bank node20 (70 :: 51 :: sites word true) (74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node21_checked, node40_checked⟩

def node2 : Certificate := .split 74 node3 node20

theorem node2_checked : bitCheck 90 31 bank node2 (70 :: 51 :: sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node3_checked, node20_checked⟩

def node74 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨77,1,4,3,2⟩, ⟨85,1,4,3,2⟩, ⟨57,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,7,5,2⟩, ⟨56,4,4,3,2⟩, ⟨74,5,4,3,1⟩, ⟨35,7,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨42,9,4,3,2⟩, ⟨43,10,4,3,1⟩, ⟨40,11,4,3,1⟩, ⟨39,12,4,3,2⟩, ⟨43,12,4,3,2⟩, ⟨37,13,4,3,2⟩, ⟨40,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨40,16,4,3,2⟩, ⟨23,17,4,3,1⟩, ⟨37,17,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node74_checked : bitCheck 90 31 bank node74 (63 :: 56 :: 79 :: 88 :: 60 :: 51 :: sites word true) (70 :: sites word false) = true := by decide +kernel

def node75 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨76,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,7,5,4⟩, ⟨56,4,4,3,3⟩, ⟨74,5,4,3,1⟩, ⟨44,6,4,3,1⟩, ⟨35,7,4,3,4⟩, ⟨36,7,4,3,3⟩, ⟨37,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨42,9,4,3,4⟩, ⟨44,10,4,3,1⟩, ⟨40,11,4,3,3⟩, ⟨43,12,4,3,3⟩, ⟨44,12,4,3,1⟩, ⟨40,13,4,3,4⟩, ⟨23,14,4,3,4⟩, ⟨23,16,4,3,1⟩, ⟨35,16,4,3,1⟩, ⟨40,16,4,3,4⟩, ⟨23,17,4,3,1⟩, ⟨37,17,4,3,3⟩, ⟨25,18,4,3,4⟩, ⟨18,19,4,3,3⟩, ⟨18,21,4,3,1⟩, ⟨76,1,14,9,2⟩, ⟨73,1,16,10,1⟩]

theorem node75_checked : bitCheck 90 31 bank node75 (56 :: 79 :: 88 :: 60 :: 51 :: sites word true) (63 :: 70 :: sites word false) = true := by decide +kernel

def node73 : Certificate := .split 63 node74 node75

theorem node73_checked : bitCheck 90 31 bank node73 (56 :: 79 :: 88 :: 60 :: 51 :: sites word true) (70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node74_checked, node75_checked⟩

def node77 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨76,1,4,3,1⟩, ⟨77,1,4,3,1⟩, ⟨85,1,4,3,3⟩, ⟨86,1,4,3,1⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨60,4,4,3,3⟩, ⟨68,4,4,3,1⟩, ⟨76,4,4,3,1⟩, ⟨39,5,4,3,4⟩, ⟨74,5,4,3,3⟩, ⟨37,6,4,3,4⟩, ⟨36,7,4,3,3⟩, ⟨37,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨36,8,4,3,4⟩, ⟨42,9,4,3,4⟩, ⟨49,11,4,3,3⟩, ⟨25,12,4,3,4⟩, ⟨39,12,4,3,3⟩, ⟨23,13,4,3,4⟩, ⟨40,13,4,3,4⟩, ⟨23,14,4,3,4⟩, ⟨35,14,4,3,1⟩, ⟨35,16,4,3,4⟩, ⟨18,21,4,3,4⟩, ⟨1,24,4,3,4⟩, ⟨74,1,7,5,1⟩, ⟨36,7,7,5,1⟩]

theorem node77_checked : bitCheck 90 31 bank node77 (49 :: 79 :: 88 :: 60 :: 51 :: sites word true) (56 :: 70 :: sites word false) = true := by decide +kernel

def node79 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨77,1,4,3,2⟩, ⟨85,1,4,3,2⟩, ⟨57,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨60,4,4,3,2⟩, ⟨74,5,4,3,1⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨36,8,4,3,2⟩, ⟨42,9,4,3,2⟩, ⟨43,10,4,3,1⟩, ⟨40,11,4,3,1⟩, ⟨39,12,4,3,2⟩, ⟨43,12,4,3,2⟩, ⟨37,13,4,3,2⟩, ⟨40,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨23,17,4,3,1⟩, ⟨37,17,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node79_checked : bitCheck 90 31 bank node79 (63 :: 79 :: 88 :: 60 :: 51 :: sites word true) (49 :: 56 :: 70 :: sites word false) = true := by decide +kernel

def node81 : Certificate := .dual 3 [⟨35,1,12,8,1⟩, ⟨77,1,4,3,1⟩, ⟨85,1,4,3,1⟩, ⟨73,2,4,3,1⟩, ⟨36,3,7,5,3⟩, ⟨51,3,4,3,3⟩, ⟨79,3,4,3,1⟩, ⟨80,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨42,4,4,3,2⟩, ⟨75,4,4,3,1⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,3⟩, ⟨36,8,4,3,3⟩, ⟨60,8,4,3,2⟩, ⟨42,9,4,3,3⟩, ⟨44,10,4,3,2⟩, ⟨40,11,4,3,1⟩, ⟨43,12,4,3,3⟩, ⟨40,13,4,3,3⟩, ⟨23,14,4,3,3⟩, ⟨36,14,4,3,1⟩, ⟨40,14,4,3,1⟩, ⟨37,17,4,3,3⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨8,27,4,3,2⟩, ⟨73,1,16,10,1⟩]

theorem node81_checked : bitCheck 90 31 bank node81 (54 :: 79 :: 88 :: 60 :: 51 :: sites word true) (63 :: 49 :: 56 :: 70 :: sites word false) = true := by decide +kernel

def node82 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨77,1,4,3,1⟩, ⟨86,1,4,3,5⟩, ⟨73,2,4,3,1⟩, ⟨79,3,4,3,5⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨60,4,4,3,7⟩, ⟨67,4,4,3,1⟩, ⟨76,4,4,3,1⟩, ⟨74,5,4,3,1⟩, ⟨36,7,4,3,7⟩, ⟨37,7,4,3,8⟩, ⟨35,8,4,3,8⟩, ⟨36,8,4,3,8⟩, ⟨60,8,4,3,1⟩, ⟨42,9,4,3,8⟩, ⟨40,11,4,3,4⟩, ⟨43,12,4,3,2⟩, ⟨40,13,4,3,8⟩, ⟨23,14,4,3,8⟩, ⟨36,14,4,3,1⟩, ⟨23,16,4,3,6⟩, ⟨35,16,4,3,5⟩, ⟨23,17,4,3,1⟩, ⟨25,18,4,3,8⟩, ⟨18,21,4,3,5⟩, ⟨18,22,4,3,2⟩, ⟨8,27,4,3,2⟩, ⟨74,1,7,5,3⟩, ⟨73,1,16,10,2⟩, ⟨71,1,18,11,1⟩]

theorem node82_checked : bitCheck 90 31 bank node82 (79 :: 88 :: 60 :: 51 :: sites word true) (54 :: 63 :: 49 :: 56 :: 70 :: sites word false) = true := by decide +kernel

def node80 : Certificate := .split 54 node81 node82

theorem node80_checked : bitCheck 90 31 bank node80 (79 :: 88 :: 60 :: 51 :: sites word true) (63 :: 49 :: 56 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node81_checked, node82_checked⟩

def node78 : Certificate := .split 63 node79 node80

theorem node78_checked : bitCheck 90 31 bank node78 (79 :: 88 :: 60 :: 51 :: sites word true) (49 :: 56 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node79_checked, node80_checked⟩

def node76 : Certificate := .split 49 node77 node78

theorem node76_checked : bitCheck 90 31 bank node76 (79 :: 88 :: 60 :: 51 :: sites word true) (56 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node77_checked, node78_checked⟩

def node72 : Certificate := .split 56 node73 node76

theorem node72_checked : bitCheck 90 31 bank node72 (79 :: 88 :: 60 :: 51 :: sites word true) (70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node73_checked, node76_checked⟩

def node87 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨50,1,4,3,1⟩, ⟨53,1,4,3,1⟩, ⟨74,1,4,3,1⟩, ⟨36,3,7,5,1⟩, ⟨44,3,4,3,1⟩, ⟨51,3,4,3,1⟩, ⟨39,5,4,3,1⟩, ⟨37,7,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨35,9,4,3,1⟩, ⟨42,9,4,3,1⟩, ⟨43,10,4,3,1⟩, ⟨42,12,4,3,1⟩, ⟨23,14,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨36,14,4,3,1⟩, ⟨40,14,4,3,1⟩, ⟨37,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨83,1,7,5,1⟩]

theorem node87_checked : bitCheck 90 31 bank node87 (53 :: 54 :: 78 :: 50 :: 88 :: 60 :: 51 :: sites word true) (79 :: 70 :: sites word false) = true := by decide +kernel

def node88 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨74,1,4,3,1⟩, ⟨85,1,4,3,2⟩, ⟨36,3,7,5,2⟩, ⟨51,3,4,3,2⟩, ⟨35,4,4,3,1⟩, ⟨43,4,4,3,1⟩, ⟨39,5,4,3,2⟩, ⟨73,5,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨36,8,4,3,2⟩, ⟨42,9,4,3,2⟩, ⟨44,10,4,3,1⟩, ⟨44,11,4,3,1⟩, ⟨56,11,4,3,2⟩, ⟨39,12,4,3,1⟩, ⟨42,12,4,3,1⟩, ⟨37,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨36,14,4,3,1⟩, ⟨40,14,4,3,2⟩, ⟨37,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,2⟩]

theorem node88_checked : bitCheck 90 31 bank node88 (54 :: 78 :: 50 :: 88 :: 60 :: 51 :: sites word true) (53 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node86 : Certificate := .split 53 node87 node88

theorem node86_checked : bitCheck 90 31 bank node86 (54 :: 78 :: 50 :: 88 :: 60 :: 51 :: sites word true) (79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node87_checked, node88_checked⟩

def node91 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨75,1,4,3,2⟩, ⟨85,1,4,3,1⟩, ⟨74,2,4,3,1⟩, ⟨76,2,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨74,4,4,3,1⟩, ⟨51,5,4,3,1⟩, ⟨61,5,4,3,1⟩, ⟨73,5,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨44,6,4,3,1⟩, ⟨60,6,4,3,2⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨36,8,4,3,2⟩, ⟨60,8,4,3,2⟩, ⟨42,9,4,3,2⟩, ⟨37,13,4,3,2⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨36,14,4,3,2⟩, ⟨36,15,4,3,2⟩, ⟨23,16,4,3,1⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node91_checked : bitCheck 90 31 bank node91 (76 :: 66 :: 78 :: 50 :: 88 :: 60 :: 51 :: sites word true) (54 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node92 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨85,1,4,3,3⟩, ⟨68,3,4,3,3⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨73,5,4,3,3⟩, ⟨60,6,4,3,6⟩, ⟨36,7,4,3,6⟩, ⟨37,7,4,3,6⟩, ⟨53,7,4,3,1⟩, ⟨68,7,4,3,1⟩, ⟨35,8,4,3,6⟩, ⟨36,8,4,3,6⟩, ⟨42,9,4,3,6⟩, ⟨44,11,4,3,3⟩, ⟨25,12,4,3,3⟩, ⟨39,12,4,3,1⟩, ⟨23,14,4,3,6⟩, ⟨25,14,4,3,5⟩, ⟨36,14,4,3,6⟩, ⟨36,15,4,3,6⟩, ⟨23,16,4,3,3⟩, ⟨18,19,4,3,4⟩, ⟨23,19,4,3,3⟩, ⟨25,19,4,3,5⟩, ⟨18,22,4,3,2⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,2⟩, ⟨83,1,7,5,3⟩, ⟨44,6,7,5,2⟩]

theorem node92_checked : bitCheck 90 31 bank node92 (66 :: 78 :: 50 :: 88 :: 60 :: 51 :: sites word true) (76 :: 54 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node90 : Certificate := .split 76 node91 node92

theorem node90_checked : bitCheck 90 31 bank node90 (66 :: 78 :: 50 :: 88 :: 60 :: 51 :: sites word true) (54 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node91_checked, node92_checked⟩

def node93 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨75,1,4,3,1⟩, ⟨85,1,4,3,7⟩, ⟨74,2,4,3,1⟩, ⟨68,3,4,3,6⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨73,5,4,3,7⟩, ⟨37,6,4,3,6⟩, ⟨35,7,4,3,1⟩, ⟨36,7,4,3,10⟩, ⟨37,7,4,3,10⟩, ⟨35,8,4,3,10⟩, ⟨36,8,4,3,10⟩, ⟨60,8,4,3,4⟩, ⟨42,9,4,3,10⟩, ⟨39,11,4,3,4⟩, ⟨39,12,4,3,3⟩, ⟨23,14,4,3,10⟩, ⟨25,14,4,3,10⟩, ⟨36,14,4,3,10⟩, ⟨23,16,4,3,4⟩, ⟨40,16,4,3,6⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,6⟩, ⟨25,19,4,3,7⟩, ⟨18,21,4,3,7⟩, ⟨18,22,4,3,3⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,7⟩, ⟨74,1,16,10,3⟩]

theorem node93_checked : bitCheck 90 31 bank node93 (78 :: 50 :: 88 :: 60 :: 51 :: sites word true) (66 :: 54 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node89 : Certificate := .split 66 node90 node93

theorem node89_checked : bitCheck 90 31 bank node89 (78 :: 50 :: 88 :: 60 :: 51 :: sites word true) (54 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node90_checked, node93_checked⟩

def node85 : Certificate := .split 54 node86 node89

theorem node85_checked : bitCheck 90 31 bank node85 (78 :: 50 :: 88 :: 60 :: 51 :: sites word true) (79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node86_checked, node89_checked⟩

def node97 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨85,1,4,3,1⟩, ⟨86,1,4,3,3⟩, ⟨35,4,4,3,4⟩, ⟨36,4,7,5,4⟩, ⟨56,4,4,3,4⟩, ⟨73,4,4,3,2⟩, ⟨76,4,4,3,4⟩, ⟨77,4,4,3,1⟩, ⟨51,5,4,3,2⟩, ⟨44,6,4,3,4⟩, ⟨55,6,4,3,2⟩, ⟨35,7,4,3,4⟩, ⟨36,7,4,3,4⟩, ⟨37,7,4,3,4⟩, ⟨60,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨42,9,4,3,4⟩, ⟨44,11,4,3,2⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,4⟩, ⟨35,16,4,3,4⟩, ⟨40,16,4,3,4⟩, ⟨37,17,4,3,4⟩, ⟨18,19,4,3,4⟩, ⟨25,19,4,3,4⟩]

theorem node97_checked : bitCheck 90 31 bank node97 (67 :: 56 :: 77 :: 50 :: 88 :: 60 :: 51 :: sites word true) (78 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node98 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨50,1,7,5,2⟩, ⟨85,1,4,3,3⟩, ⟨74,3,4,3,3⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,2⟩, ⟨36,4,7,5,6⟩, ⟨56,4,4,3,3⟩, ⟨51,5,4,3,3⟩, ⟨35,7,4,3,8⟩, ⟨36,7,4,3,8⟩, ⟨37,7,4,3,8⟩, ⟨35,8,4,3,8⟩, ⟨60,8,4,3,3⟩, ⟨42,9,4,3,8⟩, ⟨44,10,4,3,5⟩, ⟨40,11,4,3,8⟩, ⟨44,11,4,3,5⟩, ⟨37,13,4,3,5⟩, ⟨23,14,4,3,8⟩, ⟨40,14,4,3,2⟩, ⟨23,16,4,3,2⟩, ⟨40,16,4,3,8⟩, ⟨35,18,4,3,6⟩, ⟨18,19,4,3,8⟩, ⟨23,19,4,3,5⟩, ⟨25,19,4,3,3⟩, ⟨18,21,4,3,8⟩, ⟨82,1,7,5,3⟩, ⟨83,1,7,5,2⟩]

theorem node98_checked : bitCheck 90 31 bank node98 (56 :: 77 :: 50 :: 88 :: 60 :: 51 :: sites word true) (67 :: 78 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node96 : Certificate := .split 67 node97 node98

theorem node96_checked : bitCheck 90 31 bank node96 (56 :: 77 :: 50 :: 88 :: 60 :: 51 :: sites word true) (78 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node97_checked, node98_checked⟩

def node100 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨74,1,4,3,3⟩, ⟨85,1,4,3,4⟩, ⟨71,2,4,3,3⟩, ⟨71,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨76,4,4,3,1⟩, ⟨39,5,4,3,2⟩, ⟨36,7,4,3,4⟩, ⟨37,7,4,3,4⟩, ⟨68,7,4,3,4⟩, ⟨36,8,4,3,4⟩, ⟨35,8,7,5,4⟩, ⟨42,9,4,3,4⟩, ⟨39,11,4,3,2⟩, ⟨42,11,4,3,4⟩, ⟨44,11,4,3,4⟩, ⟨39,12,4,3,4⟩, ⟨23,13,4,3,1⟩, ⟨23,14,4,3,4⟩, ⟨18,18,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,4⟩, ⟨18,22,4,3,3⟩, ⟨1,24,4,3,1⟩]

theorem node100_checked : bitCheck 90 31 bank node100 (75 :: 77 :: 50 :: 88 :: 60 :: 51 :: sites word true) (56 :: 78 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node101 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨85,1,4,3,1⟩, ⟨68,3,4,3,1⟩, ⟨71,3,4,3,1⟩, ⟨74,3,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨60,4,4,3,4⟩, ⟨36,7,4,3,6⟩, ⟨37,7,4,3,6⟩, ⟨35,8,4,3,6⟩, ⟨36,8,4,3,6⟩, ⟨60,8,4,3,1⟩, ⟨42,9,4,3,6⟩, ⟨44,10,4,3,2⟩, ⟨39,11,4,3,2⟩, ⟨44,11,4,3,6⟩, ⟨37,13,4,3,5⟩, ⟨23,14,4,3,6⟩, ⟨25,14,4,3,6⟩, ⟨37,17,4,3,4⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,1⟩, ⟨18,21,4,3,6⟩, ⟨1,24,4,3,6⟩, ⟨8,27,4,3,6⟩, ⟨82,1,7,5,5⟩]

theorem node101_checked : bitCheck 90 31 bank node101 (77 :: 50 :: 88 :: 60 :: 51 :: sites word true) (75 :: 56 :: 78 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node99 : Certificate := .split 75 node100 node101

theorem node99_checked : bitCheck 90 31 bank node99 (77 :: 50 :: 88 :: 60 :: 51 :: sites word true) (56 :: 78 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node100_checked, node101_checked⟩

def node95 : Certificate := .split 56 node96 node99

theorem node95_checked : bitCheck 90 31 bank node95 (77 :: 50 :: 88 :: 60 :: 51 :: sites word true) (78 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node96_checked, node99_checked⟩

def node103 : Certificate := .dual 1 [⟨35,1,16,10,1⟩, ⟨49,1,4,3,1⟩, ⟨60,4,4,3,1⟩, ⟨39,5,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨37,7,4,3,1⟩, ⟨53,7,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨42,9,4,3,1⟩, ⟨49,11,4,3,1⟩, ⟨25,12,4,3,1⟩, ⟨39,12,4,3,1⟩, ⟨23,13,4,3,1⟩, ⟨23,14,4,3,1⟩, ⟨36,15,4,3,1⟩, ⟨1,24,4,3,1⟩, ⟨83,1,7,5,1⟩]

theorem node103_checked : bitCheck 90 31 bank node103 (49 :: 50 :: 88 :: 60 :: 51 :: sites word true) (77 :: 78 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node105 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨83,1,4,3,4⟩, ⟨85,1,4,3,6⟩, ⟨86,1,4,3,4⟩, ⟨82,2,4,3,6⟩, ⟨80,3,4,3,4⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨60,4,4,3,3⟩, ⟨68,6,4,3,3⟩, ⟨36,7,4,3,10⟩, ⟨37,7,4,3,10⟩, ⟨68,7,4,3,1⟩, ⟨35,8,4,3,10⟩, ⟨36,8,4,3,10⟩, ⟨42,9,4,3,10⟩, ⟨44,10,4,3,7⟩, ⟨56,10,4,3,10⟩, ⟨39,11,4,3,7⟩, ⟨40,11,4,3,10⟩, ⟨39,12,4,3,9⟩, ⟨23,14,4,3,10⟩, ⟨25,14,4,3,10⟩, ⟨40,14,4,3,3⟩, ⟨23,16,4,3,10⟩, ⟨23,19,4,3,3⟩, ⟨23,20,4,3,1⟩, ⟨18,21,4,3,10⟩]

theorem node105_checked : bitCheck 90 31 bank node105 (86 :: 50 :: 88 :: 60 :: 51 :: sites word true) (49 :: 77 :: 78 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node106 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨72,1,4,3,1⟩, ⟨60,2,4,3,1⟩, ⟨83,2,4,3,4⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,3⟩, ⟨36,7,4,3,4⟩, ⟨37,7,4,3,4⟩, ⟨53,7,4,3,1⟩, ⟨35,8,4,3,4⟩, ⟨36,8,4,3,3⟩, ⟨60,8,4,3,3⟩, ⟨42,9,4,3,4⟩, ⟨44,10,4,3,2⟩, ⟨39,11,4,3,1⟩, ⟨40,11,4,3,3⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,3⟩, ⟨36,15,4,3,3⟩, ⟨23,16,4,3,4⟩, ⟨18,18,4,3,2⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,3⟩, ⟨25,19,4,3,4⟩, ⟨18,21,4,3,1⟩, ⟨36,4,14,9,1⟩]

theorem node106_checked : bitCheck 90 31 bank node106 (50 :: 88 :: 60 :: 51 :: sites word true) (86 :: 49 :: 77 :: 78 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node104 : Certificate := .split 86 node105 node106

theorem node104_checked : bitCheck 90 31 bank node104 (50 :: 88 :: 60 :: 51 :: sites word true) (49 :: 77 :: 78 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node105_checked, node106_checked⟩

def node102 : Certificate := .split 49 node103 node104

theorem node102_checked : bitCheck 90 31 bank node102 (50 :: 88 :: 60 :: 51 :: sites word true) (77 :: 78 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node103_checked, node104_checked⟩

def node94 : Certificate := .split 77 node95 node102

theorem node94_checked : bitCheck 90 31 bank node94 (50 :: 88 :: 60 :: 51 :: sites word true) (78 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node95_checked, node102_checked⟩

def node84 : Certificate := .split 78 node85 node94

theorem node84_checked : bitCheck 90 31 bank node84 (50 :: 88 :: 60 :: 51 :: sites word true) (79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node85_checked, node94_checked⟩

def node108 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨85,1,4,3,1⟩, ⟨36,3,7,5,1⟩, ⟨51,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨39,5,4,3,1⟩, ⟨73,5,4,3,1⟩, ⟨37,7,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨36,8,4,3,1⟩, ⟨60,8,4,3,1⟩, ⟨42,9,4,3,1⟩, ⟨44,10,4,3,1⟩, ⟨44,11,4,3,1⟩, ⟨23,14,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨37,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node108_checked : bitCheck 90 31 bank node108 (54 :: 88 :: 60 :: 51 :: sites word true) (50 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node111 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨75,1,4,3,1⟩, ⟨85,1,4,3,1⟩, ⟨86,1,4,3,2⟩, ⟨51,2,4,3,1⟩, ⟨82,2,4,3,1⟩, ⟨57,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,3⟩, ⟨60,4,4,3,1⟩, ⟨73,5,4,3,2⟩, ⟨37,7,4,3,4⟩, ⟨57,7,4,3,1⟩, ⟨35,8,4,3,4⟩, ⟨36,8,4,3,3⟩, ⟨60,8,4,3,2⟩, ⟨42,9,4,3,4⟩, ⟨40,11,4,3,2⟩, ⟨42,11,4,3,1⟩, ⟨44,11,4,3,3⟩, ⟨25,12,4,3,4⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,2⟩, ⟨43,14,4,3,3⟩, ⟨42,15,4,3,1⟩, ⟨35,16,4,3,2⟩, ⟨40,16,4,3,1⟩, ⟨23,17,4,3,4⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨18,21,4,3,4⟩, ⟨8,27,4,3,2⟩, ⟨36,4,14,9,1⟩]

theorem node111_checked : bitCheck 90 31 bank node111 (61 :: 57 :: 88 :: 60 :: 51 :: sites word true) (54 :: 50 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node112 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨75,1,4,3,2⟩, ⟨85,1,4,3,1⟩, ⟨51,2,4,3,2⟩, ⟨82,2,4,3,2⟩, ⟨57,3,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,2⟩, ⟨37,7,4,3,3⟩, ⟨57,7,4,3,1⟩, ⟨35,8,4,3,3⟩, ⟨36,8,4,3,2⟩, ⟨42,9,4,3,3⟩, ⟨42,11,4,3,1⟩, ⟨44,11,4,3,1⟩, ⟨44,12,4,3,2⟩, ⟨23,14,4,3,3⟩, ⟨43,14,4,3,2⟩, ⟨42,15,4,3,2⟩, ⟨35,16,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨25,19,4,3,1⟩, ⟨18,21,4,3,3⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,3⟩, ⟨36,4,14,9,1⟩]

theorem node112_checked : bitCheck 90 31 bank node112 (57 :: 88 :: 60 :: 51 :: sites word true) (61 :: 54 :: 50 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node110 : Certificate := .split 61 node111 node112

theorem node110_checked : bitCheck 90 31 bank node110 (57 :: 88 :: 60 :: 51 :: sites word true) (54 :: 50 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node111_checked, node112_checked⟩

def node114 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨74,1,4,3,1⟩, ⟨85,1,4,3,2⟩, ⟨86,1,4,3,1⟩, ⟨68,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,2⟩, ⟨60,6,4,3,2⟩, ⟨37,7,4,3,3⟩, ⟨60,7,4,3,1⟩, ⟨64,7,4,3,1⟩, ⟨35,8,4,3,3⟩, ⟨36,8,4,3,2⟩, ⟨60,8,4,3,1⟩, ⟨42,9,4,3,3⟩, ⟨44,11,4,3,1⟩, ⟨23,14,4,3,3⟩, ⟨25,14,4,3,3⟩, ⟨23,16,4,3,1⟩, ⟨35,16,4,3,3⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,2⟩, ⟨37,6,7,5,1⟩, ⟨36,4,14,9,1⟩]

theorem node114_checked : bitCheck 90 31 bank node114 (67 :: 88 :: 60 :: 51 :: sites word true) (57 :: 54 :: 50 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node115 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨74,1,4,3,5⟩, ⟨85,1,4,3,19⟩, ⟨60,2,4,3,1⟩, ⟨68,3,4,3,5⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,10⟩, ⟨73,5,4,3,14⟩, ⟨60,6,4,3,10⟩, ⟨37,7,4,3,24⟩, ⟨35,8,4,3,24⟩, ⟨36,8,4,3,10⟩, ⟨60,8,4,3,4⟩, ⟨35,9,4,3,8⟩, ⟨42,9,4,3,24⟩, ⟨42,11,4,3,9⟩, ⟨44,11,4,3,13⟩, ⟨25,12,4,3,14⟩, ⟨23,14,4,3,24⟩, ⟨46,14,4,3,13⟩, ⟨23,16,4,3,11⟩, ⟨35,18,4,3,8⟩, ⟨18,19,4,3,10⟩, ⟨23,19,4,3,10⟩, ⟨25,19,4,3,20⟩, ⟨23,20,4,3,4⟩, ⟨18,21,4,3,24⟩, ⟨1,24,4,3,10⟩, ⟨8,27,4,3,15⟩, ⟨82,1,7,5,4⟩, ⟨83,1,7,5,1⟩, ⟨36,4,14,9,14⟩]

theorem node115_checked : bitCheck 90 31 bank node115 (88 :: 60 :: 51 :: sites word true) (67 :: 57 :: 54 :: 50 :: 79 :: 70 :: sites word false) = true := by decide +kernel

def node113 : Certificate := .split 67 node114 node115

theorem node113_checked : bitCheck 90 31 bank node113 (88 :: 60 :: 51 :: sites word true) (57 :: 54 :: 50 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node114_checked, node115_checked⟩

def node109 : Certificate := .split 57 node110 node113

theorem node109_checked : bitCheck 90 31 bank node109 (88 :: 60 :: 51 :: sites word true) (54 :: 50 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node110_checked, node113_checked⟩

def node107 : Certificate := .split 54 node108 node109

theorem node107_checked : bitCheck 90 31 bank node107 (88 :: 60 :: 51 :: sites word true) (50 :: 79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node108_checked, node109_checked⟩

def node83 : Certificate := .split 50 node84 node107

theorem node83_checked : bitCheck 90 31 bank node83 (88 :: 60 :: 51 :: sites word true) (79 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node84_checked, node107_checked⟩

def node71 : Certificate := .split 79 node72 node83

theorem node71_checked : bitCheck 90 31 bank node71 (88 :: 60 :: 51 :: sites word true) (70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node72_checked, node83_checked⟩

def node117 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨84,1,4,3,2⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨60,4,4,3,1⟩, ⟨39,5,4,3,3⟩, ⟨37,6,4,3,3⟩, ⟨60,6,4,3,1⟩, ⟨68,6,4,3,1⟩, ⟨35,7,4,3,3⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,3⟩, ⟨36,8,4,3,3⟩, ⟨42,9,4,3,3⟩, ⟨49,11,4,3,3⟩, ⟨25,12,4,3,3⟩, ⟨39,12,4,3,1⟩, ⟨23,13,4,3,1⟩, ⟨40,13,4,3,2⟩, ⟨23,14,4,3,3⟩, ⟨25,14,4,3,1⟩, ⟨35,14,4,3,2⟩, ⟨36,14,4,3,1⟩, ⟨35,16,4,3,2⟩, ⟨23,17,4,3,1⟩, ⟨18,21,4,3,3⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,2⟩, ⟨74,1,7,5,1⟩, ⟨60,4,7,5,1⟩]

theorem node117_checked : bitCheck 90 31 bank node117 (49 :: 60 :: 51 :: sites word true) (88 :: 70 :: sites word false) = true := by decide +kernel

def node121 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨72,1,4,3,1⟩, ⟨82,1,4,3,1⟩, ⟨83,1,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨60,4,4,3,3⟩, ⟨72,4,4,3,1⟩, ⟨36,6,7,5,3⟩, ⟨60,6,4,3,3⟩, ⟨37,7,4,3,3⟩, ⟨66,7,4,3,2⟩, ⟨35,8,4,3,3⟩, ⟨36,8,4,3,3⟩, ⟨35,9,4,3,3⟩, ⟨42,9,4,3,2⟩, ⟨56,10,4,3,2⟩, ⟨39,11,4,3,3⟩, ⟨44,11,4,3,3⟩, ⟨40,13,4,3,3⟩, ⟨23,14,4,3,3⟩, ⟨25,14,4,3,3⟩, ⟨36,15,4,3,3⟩, ⟨42,15,4,3,1⟩, ⟨37,16,4,3,1⟩, ⟨23,17,4,3,2⟩, ⟨35,18,4,3,3⟩, ⟨18,19,4,3,1⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,1⟩]

theorem node121_checked : bitCheck 90 31 bank node121 (72 :: 66 :: 53 :: 60 :: 51 :: sites word true) (49 :: 88 :: 70 :: sites word false) = true := by decide +kernel

def node122 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨73,1,4,3,1⟩, ⟨82,1,4,3,1⟩, ⟨84,1,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨74,4,4,3,1⟩, ⟨51,5,4,3,3⟩, ⟨36,7,4,3,3⟩, ⟨37,7,4,3,4⟩, ⟨66,7,4,3,3⟩, ⟨35,8,4,3,4⟩, ⟨36,8,4,3,4⟩, ⟨60,8,4,3,2⟩, ⟨35,9,4,3,4⟩, ⟨42,9,4,3,2⟩, ⟨43,10,4,3,1⟩, ⟨56,10,4,3,1⟩, ⟨42,11,4,3,3⟩, ⟨44,11,4,3,4⟩, ⟨42,12,4,3,2⟩, ⟨40,13,4,3,4⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,4⟩, ⟨36,14,4,3,1⟩, ⟨40,14,4,3,2⟩, ⟨36,15,4,3,4⟩, ⟨37,16,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨35,18,4,3,4⟩, ⟨23,19,4,3,1⟩, ⟨23,20,4,3,3⟩]

theorem node122_checked : bitCheck 90 31 bank node122 (66 :: 53 :: 60 :: 51 :: sites word true) (72 :: 49 :: 88 :: 70 :: sites word false) = true := by decide +kernel

def node120 : Certificate := .split 72 node121 node122

theorem node120_checked : bitCheck 90 31 bank node120 (66 :: 53 :: 60 :: 51 :: sites word true) (49 :: 88 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node121_checked, node122_checked⟩

def node124 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨53,1,4,3,3⟩, ⟨76,1,4,3,4⟩, ⟨84,1,4,3,2⟩, ⟨83,2,4,3,2⟩, ⟨80,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨56,4,4,3,4⟩, ⟨74,5,4,3,2⟩, ⟨68,6,4,3,1⟩, ⟨36,7,4,3,8⟩, ⟨37,7,4,3,8⟩, ⟨35,8,4,3,8⟩, ⟨36,8,4,3,8⟩, ⟨35,9,4,3,8⟩, ⟨42,9,4,3,8⟩, ⟨43,10,4,3,4⟩, ⟨42,11,4,3,4⟩, ⟨44,12,4,3,2⟩, ⟨23,14,4,3,8⟩, ⟨25,14,4,3,8⟩, ⟨40,14,4,3,1⟩, ⟨23,16,4,3,5⟩, ⟨18,18,4,3,4⟩, ⟨25,18,4,3,8⟩, ⟨35,18,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨23,20,4,3,1⟩, ⟨18,21,4,3,4⟩, ⟨72,1,16,10,4⟩]

theorem node124_checked : bitCheck 90 31 bank node124 (79 :: 53 :: 60 :: 51 :: sites word true) (66 :: 49 :: 88 :: 70 :: sites word false) = true := by decide +kernel

def node125 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨83,1,4,3,1⟩, ⟨51,2,4,3,1⟩, ⟨83,2,4,3,3⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨56,4,4,3,1⟩, ⟨74,4,4,3,3⟩, ⟨72,5,4,3,1⟩, ⟨36,7,4,3,3⟩, ⟨37,7,4,3,4⟩, ⟨35,8,4,3,3⟩, ⟨36,8,4,3,4⟩, ⟨60,8,4,3,3⟩, ⟨35,9,4,3,4⟩, ⟨42,9,4,3,4⟩, ⟨43,10,4,3,4⟩, ⟨44,10,4,3,1⟩, ⟨42,11,4,3,1⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,4⟩, ⟨36,14,4,3,1⟩, ⟨23,16,4,3,3⟩, ⟨25,17,4,3,1⟩, ⟨18,18,4,3,3⟩, ⟨35,18,4,3,1⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,4⟩, ⟨18,21,4,3,4⟩]

theorem node125_checked : bitCheck 90 31 bank node125 (53 :: 60 :: 51 :: sites word true) (79 :: 66 :: 49 :: 88 :: 70 :: sites word false) = true := by decide +kernel

def node123 : Certificate := .split 79 node124 node125

theorem node123_checked : bitCheck 90 31 bank node123 (53 :: 60 :: 51 :: sites word true) (66 :: 49 :: 88 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node124_checked, node125_checked⟩

def node119 : Certificate := .split 66 node120 node123

theorem node119_checked : bitCheck 90 31 bank node119 (53 :: 60 :: 51 :: sites word true) (49 :: 88 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node120_checked, node123_checked⟩

def node128 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨60,1,4,3,1⟩, ⟨84,1,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨51,5,4,3,1⟩, ⟨63,5,4,3,1⟩, ⟨37,7,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨36,8,4,3,1⟩, ⟨42,9,4,3,1⟩, ⟨39,12,4,3,1⟩, ⟨50,13,4,3,1⟩, ⟨23,14,4,3,1⟩, ⟨23,16,4,3,1⟩, ⟨23,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨18,21,4,3,1⟩]

theorem node128_checked : bitCheck 90 31 bank node128 (63 :: 61 :: 60 :: 51 :: sites word true) (53 :: 49 :: 88 :: 70 :: sites word false) = true := by decide +kernel

def node129 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨75,1,4,3,4⟩, ⟨84,1,4,3,5⟩, ⟨71,2,4,3,2⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨56,4,4,3,1⟩, ⟨51,5,4,3,5⟩, ⟨61,5,4,3,1⟩, ⟨55,6,4,3,1⟩, ⟨37,7,4,3,6⟩, ⟨35,8,4,3,6⟩, ⟨36,8,4,3,6⟩, ⟨60,8,4,3,1⟩, ⟨42,9,4,3,6⟩, ⟨55,9,4,3,2⟩, ⟨39,11,4,3,4⟩, ⟨40,11,4,3,1⟩, ⟨23,14,4,3,5⟩, ⟨36,14,4,3,2⟩, ⟨40,14,4,3,4⟩, ⟨23,16,4,3,3⟩, ⟨35,16,4,3,5⟩, ⟨23,17,4,3,6⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,6⟩, ⟨23,19,4,3,6⟩, ⟨18,21,4,3,6⟩, ⟨23,21,4,3,1⟩, ⟨8,27,4,3,5⟩]

theorem node129_checked : bitCheck 90 31 bank node129 (61 :: 60 :: 51 :: sites word true) (63 :: 53 :: 49 :: 88 :: 70 :: sites word false) = true := by decide +kernel

def node127 : Certificate := .split 63 node128 node129

theorem node127_checked : bitCheck 90 31 bank node127 (61 :: 60 :: 51 :: sites word true) (53 :: 49 :: 88 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node128_checked, node129_checked⟩

def node131 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨77,1,4,3,3⟩, ⟨84,1,4,3,6⟩, ⟨73,2,4,3,1⟩, ⟨80,2,4,3,1⟩, ⟨36,3,7,5,8⟩, ⟨51,3,4,3,8⟩, ⟨77,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨56,4,4,3,1⟩, ⟨74,5,4,3,1⟩, ⟨67,6,4,3,2⟩, ⟨71,6,4,3,1⟩, ⟨37,7,4,3,8⟩, ⟨66,7,4,3,2⟩, ⟨35,8,4,3,8⟩, ⟨36,8,4,3,8⟩, ⟨42,9,4,3,8⟩, ⟨44,10,4,3,7⟩, ⟨40,11,4,3,2⟩, ⟨44,11,4,3,1⟩, ⟨42,12,4,3,5⟩, ⟨37,13,4,3,8⟩, ⟨23,14,4,3,8⟩, ⟨40,14,4,3,7⟩, ⟨23,16,4,3,7⟩, ⟨35,16,4,3,6⟩, ⟨18,18,4,3,8⟩, ⟨18,19,4,3,7⟩, ⟨18,21,4,3,8⟩, ⟨8,27,4,3,6⟩]

theorem node131_checked : bitCheck 90 31 bank node131 (54 :: 60 :: 51 :: sites word true) (61 :: 53 :: 49 :: 88 :: 70 :: sites word false) = true := by decide +kernel

def node133 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨76,1,4,3,1⟩, ⟨77,1,4,3,1⟩, ⟨84,1,4,3,2⟩, ⟨76,2,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨63,5,4,3,1⟩, ⟨60,6,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨36,8,4,3,2⟩, ⟨42,9,4,3,2⟩, ⟨40,11,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨36,14,4,3,2⟩, ⟨23,16,4,3,2⟩, ⟨35,16,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨25,19,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨8,27,4,3,1⟩]

theorem node133_checked : bitCheck 90 31 bank node133 (78 :: 60 :: 51 :: sites word true) (54 :: 61 :: 53 :: 49 :: 88 :: 70 :: sites word false) = true := by decide +kernel

def node134 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨84,1,4,3,5⟩, ⟨73,2,4,3,1⟩, ⟨71,3,4,3,3⟩, ⟨76,3,4,3,3⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨60,4,4,3,7⟩, ⟨74,5,4,3,2⟩, ⟨36,7,4,3,6⟩, ⟨37,7,4,3,8⟩, ⟨66,7,4,3,3⟩, ⟨35,8,4,3,8⟩, ⟨36,8,4,3,8⟩, ⟨42,9,4,3,8⟩, ⟨56,10,4,3,2⟩, ⟨40,11,4,3,3⟩, ⟨44,11,4,3,3⟩, ⟨39,12,4,3,1⟩, ⟨43,12,4,3,1⟩, ⟨37,13,4,3,2⟩, ⟨23,14,4,3,7⟩, ⟨37,14,4,3,1⟩, ⟨23,16,4,3,4⟩, ⟨35,16,4,3,7⟩, ⟨23,17,4,3,2⟩, ⟨18,19,4,3,6⟩, ⟨25,19,4,3,5⟩, ⟨18,21,4,3,8⟩, ⟨8,27,4,3,5⟩, ⟨71,3,7,5,1⟩, ⟨60,4,7,5,1⟩]

theorem node134_checked : bitCheck 90 31 bank node134 (60 :: 51 :: sites word true) (78 :: 54 :: 61 :: 53 :: 49 :: 88 :: 70 :: sites word false) = true := by decide +kernel

def node132 : Certificate := .split 78 node133 node134

theorem node132_checked : bitCheck 90 31 bank node132 (60 :: 51 :: sites word true) (54 :: 61 :: 53 :: 49 :: 88 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node133_checked, node134_checked⟩

def node130 : Certificate := .split 54 node131 node132

theorem node130_checked : bitCheck 90 31 bank node130 (60 :: 51 :: sites word true) (61 :: 53 :: 49 :: 88 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node131_checked, node132_checked⟩

def node126 : Certificate := .split 61 node127 node130

theorem node126_checked : bitCheck 90 31 bank node126 (60 :: 51 :: sites word true) (53 :: 49 :: 88 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node127_checked, node130_checked⟩

def node118 : Certificate := .split 53 node119 node126

theorem node118_checked : bitCheck 90 31 bank node118 (60 :: 51 :: sites word true) (49 :: 88 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node119_checked, node126_checked⟩

def node116 : Certificate := .split 49 node117 node118

theorem node116_checked : bitCheck 90 31 bank node116 (60 :: 51 :: sites word true) (88 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node117_checked, node118_checked⟩

def node70 : Certificate := .split 88 node71 node116

theorem node70_checked : bitCheck 90 31 bank node70 (60 :: 51 :: sites word true) (70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node71_checked, node116_checked⟩

def node138 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨73,1,4,3,1⟩, ⟨69,2,4,3,2⟩, ⟨73,2,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨61,7,4,3,1⟩, ⟨68,7,4,3,1⟩, ⟨35,8,4,3,2⟩, ⟨55,9,4,3,2⟩, ⟨40,11,4,3,2⟩, ⟨39,12,4,3,2⟩, ⟨42,12,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨36,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨18,18,4,3,1⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨1,24,4,3,2⟩, ⟨82,1,7,5,1⟩, ⟨72,1,18,11,1⟩]

theorem node138_checked : bitCheck 90 31 bank node138 (75 :: 82 :: 73 :: 51 :: sites word true) (60 :: 70 :: sites word false) = true := by decide +kernel

def node140 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨84,1,4,3,3⟩, ⟨80,2,4,3,2⟩, ⟨73,3,4,3,5⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨67,5,4,3,3⟩, ⟨68,5,4,3,5⟩, ⟨72,5,4,3,2⟩, ⟨36,7,4,3,3⟩, ⟨37,7,4,3,8⟩, ⟨35,8,4,3,8⟩, ⟨55,9,4,3,8⟩, ⟨39,11,4,3,5⟩, ⟨40,11,4,3,8⟩, ⟨43,13,4,3,3⟩, ⟨23,14,4,3,8⟩, ⟨25,14,4,3,2⟩, ⟨36,15,4,3,5⟩, ⟨37,16,4,3,2⟩, ⟨40,16,4,3,5⟩, ⟨1,17,4,3,8⟩, ⟨23,17,4,3,5⟩, ⟨18,18,4,3,8⟩, ⟨35,18,4,3,5⟩, ⟨23,19,4,3,3⟩, ⟨25,19,4,3,8⟩, ⟨1,24,4,3,8⟩, ⟨66,1,24,14,3⟩]

theorem node140_checked : bitCheck 90 31 bank node140 (72 :: 82 :: 73 :: 51 :: sites word true) (75 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node142 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨86,1,4,3,1⟩, ⟨36,3,7,5,2⟩, ⟨73,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨73,4,4,3,1⟩, ⟨39,5,4,3,2⟩, ⟨51,5,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨44,10,4,3,2⟩, ⟨40,11,4,3,2⟩, ⟨42,12,4,3,1⟩, ⟨43,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,1⟩, ⟨40,14,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨23,16,4,3,2⟩, ⟨35,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,2⟩, ⟨76,1,14,9,1⟩]

theorem node142_checked : bitCheck 90 31 bank node142 (54 :: 82 :: 73 :: 51 :: sites word true) (72 :: 75 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node143 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨82,1,4,3,5⟩, ⟨86,1,4,3,6⟩, ⟨82,2,4,3,1⟩, ⟨68,3,4,3,4⟩, ⟨73,3,4,3,7⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨51,5,4,3,2⟩, ⟨68,5,4,3,1⟩, ⟨36,7,4,3,5⟩, ⟨37,7,4,3,10⟩, ⟨35,8,4,3,10⟩, ⟨61,8,4,3,1⟩, ⟨55,9,4,3,5⟩, ⟨40,11,4,3,10⟩, ⟨44,11,4,3,1⟩, ⟨43,13,4,3,8⟩, ⟨23,14,4,3,10⟩, ⟨25,14,4,3,9⟩, ⟨36,14,4,3,5⟩, ⟨36,15,4,3,6⟩, ⟨23,16,4,3,4⟩, ⟨1,17,4,3,10⟩, ⟨23,17,4,3,5⟩, ⟨35,18,4,3,1⟩, ⟨23,19,4,3,7⟩, ⟨25,19,4,3,10⟩, ⟨1,24,4,3,10⟩, ⟨76,1,14,9,2⟩, ⟨66,1,24,14,1⟩]

theorem node143_checked : bitCheck 90 31 bank node143 (82 :: 73 :: 51 :: sites word true) (54 :: 72 :: 75 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node141 : Certificate := .split 54 node142 node143

theorem node141_checked : bitCheck 90 31 bank node141 (82 :: 73 :: 51 :: sites word true) (72 :: 75 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node142_checked, node143_checked⟩

def node139 : Certificate := .split 72 node140 node141

theorem node139_checked : bitCheck 90 31 bank node139 (82 :: 73 :: 51 :: sites word true) (75 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node140_checked, node141_checked⟩

def node137 : Certificate := .split 75 node138 node139

theorem node137_checked : bitCheck 90 31 bank node137 (82 :: 73 :: 51 :: sites word true) (60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node138_checked, node139_checked⟩

def node146 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨73,1,4,3,1⟩, ⟨84,1,4,3,3⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨51,5,4,3,3⟩, ⟨73,5,4,3,3⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,1⟩, ⟨53,8,4,3,3⟩, ⟨35,9,4,3,3⟩, ⟨43,10,4,3,3⟩, ⟨44,10,4,3,1⟩, ⟨39,11,4,3,1⟩, ⟨42,11,4,3,2⟩, ⟨25,12,4,3,3⟩, ⟨42,13,4,3,3⟩, ⟨23,14,4,3,3⟩, ⟨25,14,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨23,17,4,3,1⟩, ⟨25,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,3⟩, ⟨35,18,4,3,3⟩, ⟨23,19,4,3,3⟩]

theorem node146_checked : bitCheck 90 31 bank node146 (53 :: 61 :: 73 :: 51 :: sites word true) (82 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node148 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨84,1,4,3,1⟩, ⟨86,1,4,3,7⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨64,4,4,3,5⟩, ⟨69,4,4,3,1⟩, ⟨73,4,4,3,7⟩, ⟨51,5,4,3,8⟩, ⟨63,5,4,3,3⟩, ⟨35,7,4,3,8⟩, ⟨37,7,4,3,8⟩, ⟨35,8,4,3,8⟩, ⟨39,11,4,3,1⟩, ⟨40,11,4,3,8⟩, ⟨56,11,4,3,1⟩, ⟨37,13,4,3,3⟩, ⟨23,14,4,3,8⟩, ⟨36,14,4,3,3⟩, ⟨39,15,4,3,7⟩, ⟨23,16,4,3,8⟩, ⟨35,16,4,3,7⟩, ⟨40,16,4,3,1⟩, ⟨1,17,4,3,8⟩, ⟨23,17,4,3,8⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,8⟩, ⟨18,19,4,3,8⟩, ⟨23,19,4,3,8⟩, ⟨23,20,4,3,1⟩]

theorem node148_checked : bitCheck 90 31 bank node148 (56 :: 61 :: 73 :: 51 :: sites word true) (53 :: 82 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node149 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨73,1,4,3,1⟩, ⟨86,1,4,3,2⟩, ⟨71,2,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨64,4,4,3,2⟩, ⟨63,5,4,3,2⟩, ⟨37,6,7,5,2⟩, ⟨36,7,4,3,1⟩, ⟨37,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨61,8,4,3,2⟩, ⟨40,11,4,3,4⟩, ⟨25,12,4,3,2⟩, ⟨39,12,4,3,1⟩, ⟨37,13,4,3,1⟩, ⟨23,14,4,3,4⟩, ⟨36,14,4,3,2⟩, ⟨36,15,4,3,4⟩, ⟨39,15,4,3,2⟩, ⟨23,16,4,3,2⟩, ⟨35,16,4,3,2⟩, ⟨1,17,4,3,4⟩, ⟨23,17,4,3,3⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,4⟩, ⟨23,19,4,3,4⟩, ⟨83,1,7,5,2⟩]

theorem node149_checked : bitCheck 90 31 bank node149 (61 :: 73 :: 51 :: sites word true) (56 :: 53 :: 82 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node147 : Certificate := .split 56 node148 node149

theorem node147_checked : bitCheck 90 31 bank node147 (61 :: 73 :: 51 :: sites word true) (53 :: 82 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node148_checked, node149_checked⟩

def node145 : Certificate := .split 53 node146 node147

theorem node145_checked : bitCheck 90 31 bank node145 (61 :: 73 :: 51 :: sites word true) (82 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node146_checked, node147_checked⟩

def node152 : Certificate := .dual 120 [⟨35,1,12,8,120⟩, ⟨50,1,4,3,120⟩, ⟨71,1,4,3,28⟩, ⟨73,1,4,3,33⟩, ⟨86,1,4,3,38⟩, ⟨68,3,4,3,1⟩, ⟨35,4,4,3,120⟩, ⟨36,4,4,3,120⟩, ⟨64,4,4,3,5⟩, ⟨69,4,4,3,6⟩, ⟨68,5,4,3,57⟩, ⟨69,5,4,3,57⟩, ⟨37,7,4,3,120⟩, ⟨35,8,4,3,120⟩, ⟨35,9,4,3,120⟩, ⟨43,10,4,3,120⟩, ⟨44,10,4,3,116⟩, ⟨56,10,4,3,19⟩, ⟨44,11,4,3,49⟩, ⟨44,12,4,3,57⟩, ⟨23,14,4,3,120⟩, ⟨25,14,4,3,120⟩, ⟨36,15,4,3,51⟩, ⟨23,16,4,3,51⟩, ⟨37,16,4,3,57⟩, ⟨39,16,4,3,19⟩, ⟨40,16,4,3,19⟩, ⟨23,17,4,3,120⟩, ⟨18,18,4,3,5⟩, ⟨35,18,4,3,19⟩, ⟨18,19,4,3,24⟩, ⟨1,24,4,3,120⟩, ⟨72,1,18,11,63⟩]

theorem node152_checked : bitCheck 90 31 bank node152 (53 :: 74 :: 73 :: 51 :: sites word true) (61 :: 82 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node154 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨73,1,4,3,2⟩, ⟨85,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨72,2,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨73,4,4,3,1⟩, ⟨69,5,4,3,2⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,3⟩, ⟨44,10,4,3,3⟩, ⟨40,11,4,3,3⟩, ⟨44,11,4,3,1⟩, ⟨44,12,4,3,2⟩, ⟨37,13,4,3,3⟩, ⟨23,14,4,3,3⟩, ⟨36,15,4,3,1⟩, ⟨23,16,4,3,2⟩, ⟨35,16,4,3,2⟩, ⟨1,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨1,24,4,3,3⟩, ⟨66,1,24,14,1⟩]

theorem node154_checked : bitCheck 90 31 bank node154 (76 :: 74 :: 73 :: 51 :: sites word true) (53 :: 61 :: 82 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node155 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨85,1,4,3,5⟩, ⟨86,1,4,3,5⟩, ⟨67,2,4,3,3⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨73,4,4,3,3⟩, ⟨77,4,4,3,2⟩, ⟨69,5,4,3,7⟩, ⟨74,5,4,3,3⟩, ⟨36,7,4,3,2⟩, ⟨37,7,4,3,12⟩, ⟨35,8,4,3,12⟩, ⟨44,10,4,3,2⟩, ⟨40,11,4,3,12⟩, ⟨44,11,4,3,5⟩, ⟨39,12,4,3,9⟩, ⟨44,12,4,3,10⟩, ⟨23,14,4,3,12⟩, ⟨36,14,4,3,10⟩, ⟨36,15,4,3,5⟩, ⟨23,16,4,3,7⟩, ⟨35,16,4,3,7⟩, ⟨1,17,4,3,12⟩, ⟨23,17,4,3,10⟩, ⟨18,18,4,3,10⟩, ⟨18,19,4,3,2⟩, ⟨23,20,4,3,3⟩, ⟨1,24,4,3,12⟩, ⟨66,1,24,14,2⟩]

theorem node155_checked : bitCheck 90 31 bank node155 (74 :: 73 :: 51 :: sites word true) (76 :: 53 :: 61 :: 82 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node153 : Certificate := .split 76 node154 node155

theorem node153_checked : bitCheck 90 31 bank node153 (74 :: 73 :: 51 :: sites word true) (53 :: 61 :: 82 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node154_checked, node155_checked⟩

def node151 : Certificate := .split 53 node152 node153

theorem node151_checked : bitCheck 90 31 bank node151 (74 :: 73 :: 51 :: sites word true) (61 :: 82 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node152_checked, node153_checked⟩

def node157 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨77,1,4,3,1⟩, ⟨84,1,4,3,1⟩, ⟨86,1,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨63,5,4,3,1⟩, ⟨51,6,4,3,3⟩, ⟨67,6,4,3,2⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,3⟩, ⟨43,10,4,3,3⟩, ⟨40,11,4,3,1⟩, ⟨51,11,4,3,2⟩, ⟨56,11,4,3,1⟩, ⟨39,12,4,3,3⟩, ⟨44,12,4,3,2⟩, ⟨37,13,4,3,3⟩, ⟨23,14,4,3,3⟩, ⟨35,14,4,3,2⟩, ⟨36,15,4,3,3⟩, ⟨23,16,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨18,18,4,3,3⟩, ⟨23,20,4,3,3⟩, ⟨1,24,4,3,1⟩]

theorem node157_checked : bitCheck 90 31 bank node157 (63 :: 73 :: 51 :: sites word true) (74 :: 61 :: 82 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node159 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨75,1,4,3,2⟩, ⟨86,1,4,3,2⟩, ⟨73,2,4,3,1⟩, ⟨80,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨68,5,4,3,1⟩, ⟨67,6,4,3,2⟩, ⟨36,7,4,3,4⟩, ⟨37,7,4,3,4⟩, ⟨66,7,4,3,1⟩, ⟨35,8,4,3,3⟩, ⟨35,8,7,5,1⟩, ⟨40,11,4,3,4⟩, ⟨42,11,4,3,3⟩, ⟨42,13,4,3,1⟩, ⟨23,14,4,3,4⟩, ⟨36,15,4,3,2⟩, ⟨39,15,4,3,2⟩, ⟨23,16,4,3,3⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,4⟩, ⟨18,18,4,3,2⟩, ⟨18,19,4,3,4⟩, ⟨1,24,4,3,4⟩, ⟨64,4,7,5,1⟩, ⟨66,1,24,14,1⟩]

theorem node159_checked : bitCheck 90 31 bank node159 (75 :: 73 :: 51 :: sites word true) (63 :: 74 :: 61 :: 82 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node160 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨76,1,4,3,8⟩, ⟨86,1,4,3,4⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨64,4,4,3,2⟩, ⟨69,4,4,3,2⟩, ⟨36,7,4,3,4⟩, ⟨37,7,4,3,10⟩, ⟨43,7,4,3,4⟩, ⟨35,8,4,3,10⟩, ⟨56,8,4,3,2⟩, ⟨40,11,4,3,10⟩, ⟨44,11,4,3,1⟩, ⟨43,12,4,3,1⟩, ⟨44,12,4,3,8⟩, ⟨40,13,4,3,1⟩, ⟨23,14,4,3,10⟩, ⟨25,14,4,3,5⟩, ⟨36,15,4,3,8⟩, ⟨39,15,4,3,4⟩, ⟨23,16,4,3,8⟩, ⟨35,16,4,3,4⟩, ⟨37,16,4,3,4⟩, ⟨1,17,4,3,10⟩, ⟨18,18,4,3,6⟩, ⟨1,24,4,3,10⟩, ⟨83,1,7,5,6⟩, ⟨36,7,7,5,2⟩]

theorem node160_checked : bitCheck 90 31 bank node160 (73 :: 51 :: sites word true) (75 :: 63 :: 74 :: 61 :: 82 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node158 : Certificate := .split 75 node159 node160

theorem node158_checked : bitCheck 90 31 bank node158 (73 :: 51 :: sites word true) (63 :: 74 :: 61 :: 82 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node159_checked, node160_checked⟩

def node156 : Certificate := .split 63 node157 node158

theorem node156_checked : bitCheck 90 31 bank node156 (73 :: 51 :: sites word true) (74 :: 61 :: 82 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node157_checked, node158_checked⟩

def node150 : Certificate := .split 74 node151 node156

theorem node150_checked : bitCheck 90 31 bank node150 (73 :: 51 :: sites word true) (61 :: 82 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node151_checked, node156_checked⟩

def node144 : Certificate := .split 61 node145 node150

theorem node144_checked : bitCheck 90 31 bank node144 (73 :: 51 :: sites word true) (82 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node145_checked, node150_checked⟩

def node136 : Certificate := .split 82 node137 node144

theorem node136_checked : bitCheck 90 31 bank node136 (73 :: 51 :: sites word true) (60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node137_checked, node144_checked⟩

def node164 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,1⟩, ⟨76,3,4,3,1⟩, ⟨36,4,4,3,2⟩, ⟨35,4,7,5,2⟩, ⟨64,5,4,3,1⟩, ⟨37,6,4,3,2⟩, ⟨36,7,4,3,1⟩, ⟨37,7,4,3,2⟩, ⟨44,11,4,3,1⟩, ⟨39,12,4,3,1⟩, ⟨43,12,4,3,2⟩, ⟨44,12,4,3,1⟩, ⟨40,13,4,3,1⟩, ⟨42,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨36,14,4,3,1⟩, ⟨23,16,4,3,2⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨23,17,4,3,1⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,1⟩, ⟨76,1,14,9,1⟩]

theorem node164_checked : bitCheck 90 31 bank node164 (55 :: 79 :: 85 :: 51 :: sites word true) (73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node166 : Certificate := .dual 120 [⟨35,1,12,8,120⟩, ⟨85,1,4,3,25⟩, ⟨68,3,4,3,60⟩, ⟨76,3,4,3,25⟩, ⟨79,3,4,3,35⟩, ⟨35,4,4,3,120⟩, ⟨36,4,4,3,120⟩, ⟨67,4,4,3,11⟩, ⟨64,5,4,3,60⟩, ⟨69,5,4,3,49⟩, ⟨74,5,4,3,11⟩, ⟨68,6,4,3,28⟩, ⟨35,7,4,3,88⟩, ⟨37,7,4,3,120⟩, ⟨64,7,4,3,14⟩, ⟨35,8,4,3,120⟩, ⟨63,8,4,3,35⟩, ⟨39,12,4,3,49⟩, ⟨50,12,4,3,7⟩, ⟨23,13,4,3,32⟩, ⟨37,13,4,3,35⟩, ⟨40,13,4,3,60⟩, ⟨23,14,4,3,120⟩, ⟨25,14,4,3,49⟩, ⟨36,14,4,3,46⟩, ⟨36,15,4,3,60⟩, ⟨35,16,4,3,60⟩, ⟨37,16,4,3,11⟩, ⟨1,17,4,3,120⟩, ⟨23,17,4,3,120⟩, ⟨18,18,4,3,120⟩, ⟨25,18,4,3,120⟩, ⟨8,27,4,3,49⟩, ⟨44,6,7,5,32⟩, ⟨74,1,16,10,60⟩]

theorem node166_checked : bitCheck 90 31 bank node166 (74 :: 79 :: 85 :: 51 :: sites word true) (55 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node168 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨66,1,4,3,8⟩, ⟨77,1,4,3,4⟩, ⟨84,1,4,3,4⟩, ⟨85,1,4,3,8⟩, ⟨76,3,4,3,11⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨67,4,4,3,4⟩, ⟨77,4,4,3,8⟩, ⟨39,5,4,3,1⟩, ⟨51,6,4,3,1⟩, ⟨35,7,4,3,8⟩, ⟨36,7,4,3,11⟩, ⟨37,7,4,3,12⟩, ⟨64,7,4,3,8⟩, ⟨35,8,4,3,12⟩, ⟨64,8,4,3,4⟩, ⟨39,12,4,3,8⟩, ⟨44,12,4,3,4⟩, ⟨23,13,4,3,3⟩, ⟨37,13,4,3,1⟩, ⟨23,14,4,3,12⟩, ⟨25,14,4,3,12⟩, ⟨36,15,4,3,4⟩, ⟨39,15,4,3,3⟩, ⟨35,16,4,3,12⟩, ⟨1,17,4,3,12⟩, ⟨18,18,4,3,8⟩, ⟨25,18,4,3,12⟩, ⟨25,19,4,3,1⟩, ⟨18,22,4,3,5⟩, ⟨8,27,4,3,4⟩]

theorem node168_checked : bitCheck 90 31 bank node168 (67 :: 79 :: 85 :: 51 :: sites word true) (74 :: 55 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node169 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨77,1,4,3,5⟩, ⟨84,1,4,3,5⟩, ⟨85,1,4,3,3⟩, ⟨76,3,4,3,3⟩, ⟨79,3,4,3,5⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨64,4,4,3,5⟩, ⟨71,4,4,3,2⟩, ⟨39,5,4,3,5⟩, ⟨71,6,4,3,3⟩, ⟨35,7,4,3,3⟩, ⟨36,7,4,3,8⟩, ⟨37,7,4,3,8⟩, ⟨64,7,4,3,3⟩, ⟨35,8,4,3,8⟩, ⟨39,12,4,3,5⟩, ⟨44,12,4,3,3⟩, ⟨23,14,4,3,8⟩, ⟨36,15,4,3,8⟩, ⟨37,16,4,3,8⟩, ⟨1,17,4,3,8⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,8⟩, ⟨18,19,4,3,2⟩, ⟨23,20,4,3,3⟩, ⟨18,22,4,3,3⟩, ⟨8,27,4,3,5⟩]

theorem node169_checked : bitCheck 90 31 bank node169 (79 :: 85 :: 51 :: sites word true) (67 :: 74 :: 55 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node167 : Certificate := .split 67 node168 node169

theorem node167_checked : bitCheck 90 31 bank node167 (79 :: 85 :: 51 :: sites word true) (74 :: 55 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node168_checked, node169_checked⟩

def node165 : Certificate := .split 74 node166 node167

theorem node165_checked : bitCheck 90 31 bank node165 (79 :: 85 :: 51 :: sites word true) (55 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node166_checked, node167_checked⟩

def node163 : Certificate := .split 55 node164 node165

theorem node163_checked : bitCheck 90 31 bank node163 (79 :: 85 :: 51 :: sites word true) (73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node164_checked, node165_checked⟩

def node171 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨84,1,4,3,1⟩, ⟨85,1,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨64,4,4,3,1⟩, ⟨39,5,4,3,6⟩, ⟨37,6,4,3,6⟩, ⟨35,7,4,3,6⟩, ⟨36,7,4,3,4⟩, ⟨37,7,4,3,6⟩, ⟨64,7,4,3,1⟩, ⟨35,8,4,3,6⟩, ⟨42,11,4,3,1⟩, ⟨25,12,4,3,6⟩, ⟨39,12,4,3,2⟩, ⟨23,13,4,3,6⟩, ⟨23,14,4,3,6⟩, ⟨25,14,4,3,2⟩, ⟨35,14,4,3,2⟩, ⟨36,14,4,3,2⟩, ⟨36,15,4,3,3⟩, ⟨35,16,4,3,1⟩, ⟨37,16,4,3,3⟩, ⟨1,17,4,3,6⟩, ⟨23,17,4,3,2⟩, ⟨35,18,4,3,1⟩, ⟨25,19,4,3,3⟩, ⟨71,3,7,5,1⟩, ⟨64,4,7,5,2⟩, ⟨66,1,24,14,3⟩]

theorem node171_checked : bitCheck 90 31 bank node171 (49 :: 85 :: 51 :: sites word true) (79 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node173 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨54,1,4,3,1⟩, ⟨85,1,4,3,3⟩, ⟨36,3,7,5,3⟩, ⟨35,4,4,3,3⟩, ⟨77,4,4,3,3⟩, ⟨36,7,4,3,1⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,3⟩, ⟨35,9,4,3,3⟩, ⟨44,10,4,3,3⟩, ⟨43,11,4,3,1⟩, ⟨39,12,4,3,1⟩, ⟨42,12,4,3,3⟩, ⟨37,13,4,3,2⟩, ⟨23,14,4,3,2⟩, ⟨40,14,4,3,3⟩, ⟨43,14,4,3,1⟩, ⟨39,15,4,3,3⟩, ⟨23,16,4,3,2⟩, ⟨35,16,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨18,18,4,3,3⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,3⟩]

theorem node173_checked : bitCheck 90 31 bank node173 (54 :: 85 :: 51 :: sites word true) (49 :: 79 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node175 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨85,1,4,3,3⟩, ⟨68,3,4,3,2⟩, ⟨71,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨64,4,4,3,1⟩, ⟨37,7,4,3,4⟩, ⟨64,7,4,3,3⟩, ⟨35,8,4,3,4⟩, ⟨39,11,4,3,2⟩, ⟨37,13,4,3,2⟩, ⟨43,13,4,3,1⟩, ⟨23,14,4,3,4⟩, ⟨43,14,4,3,4⟩, ⟨36,15,4,3,3⟩, ⟨23,16,4,3,4⟩, ⟨35,16,4,3,3⟩, ⟨37,16,4,3,2⟩, ⟨1,17,4,3,4⟩, ⟨35,18,4,3,2⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨18,22,4,3,3⟩, ⟨8,27,4,3,1⟩, ⟨66,1,24,14,1⟩]

theorem node175_checked : bitCheck 90 31 bank node175 (71 :: 85 :: 51 :: sites word true) (54 :: 49 :: 79 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node176 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨84,1,4,3,1⟩, ⟨85,1,4,3,4⟩, ⟨72,2,4,3,3⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨64,4,4,3,2⟩, ⟨77,4,4,3,1⟩, ⟨36,7,4,3,3⟩, ⟨37,7,4,3,6⟩, ⟨35,8,4,3,6⟩, ⟨61,8,4,3,1⟩, ⟨44,11,4,3,4⟩, ⟨42,13,4,3,2⟩, ⟨23,14,4,3,6⟩, ⟨25,14,4,3,1⟩, ⟨36,14,4,3,3⟩, ⟨36,15,4,3,2⟩, ⟨35,16,4,3,5⟩, ⟨37,16,4,3,5⟩, ⟨1,17,4,3,6⟩, ⟨23,17,4,3,3⟩, ⟨18,19,4,3,6⟩, ⟨23,19,4,3,5⟩, ⟨25,19,4,3,6⟩, ⟨18,22,4,3,2⟩, ⟨8,27,4,3,4⟩, ⟨83,1,7,5,1⟩, ⟨64,4,7,5,1⟩]

theorem node176_checked : bitCheck 90 31 bank node176 (85 :: 51 :: sites word true) (71 :: 54 :: 49 :: 79 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node174 : Certificate := .split 71 node175 node176

theorem node174_checked : bitCheck 90 31 bank node174 (85 :: 51 :: sites word true) (54 :: 49 :: 79 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node175_checked, node176_checked⟩

def node172 : Certificate := .split 54 node173 node174

theorem node172_checked : bitCheck 90 31 bank node172 (85 :: 51 :: sites word true) (49 :: 79 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node173_checked, node174_checked⟩

def node170 : Certificate := .split 49 node171 node172

theorem node170_checked : bitCheck 90 31 bank node170 (85 :: 51 :: sites word true) (79 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node171_checked, node172_checked⟩

def node162 : Certificate := .split 79 node163 node170

theorem node162_checked : bitCheck 90 31 bank node162 (85 :: 51 :: sites word true) (73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node163_checked, node170_checked⟩

def node180 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨86,1,4,3,8⟩, ⟨49,2,4,3,4⟩, ⟨51,2,4,3,8⟩, ⟨80,3,4,3,1⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨64,4,4,3,8⟩, ⟨72,5,4,3,1⟩, ⟨74,5,4,3,5⟩, ⟨35,7,4,3,8⟩, ⟨36,7,4,3,3⟩, ⟨37,7,4,3,12⟩, ⟨35,8,4,3,12⟩, ⟨53,8,4,3,8⟩, ⟨35,9,4,3,12⟩, ⟨44,10,4,3,6⟩, ⟨42,11,4,3,12⟩, ⟨44,12,4,3,2⟩, ⟨40,13,4,3,3⟩, ⟨43,13,4,3,2⟩, ⟨23,14,4,3,12⟩, ⟨25,14,4,3,12⟩, ⟨36,14,4,3,9⟩, ⟨40,14,4,3,1⟩, ⟨36,15,4,3,9⟩, ⟨39,15,4,3,2⟩, ⟨1,17,4,3,12⟩, ⟨23,17,4,3,1⟩, ⟨18,18,4,3,2⟩, ⟨35,18,4,3,12⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,4⟩, ⟨23,20,4,3,8⟩, ⟨64,4,7,5,1⟩, ⟨76,1,14,9,3⟩]

theorem node180_checked : bitCheck 90 31 bank node180 (64 :: 53 :: 89 :: 51 :: sites word true) (85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node181 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨75,1,4,3,1⟩, ⟨86,1,4,3,7⟩, ⟨49,2,4,3,7⟩, ⟨72,2,4,3,5⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨68,4,4,3,1⟩, ⟨74,5,4,3,2⟩, ⟨66,6,4,3,1⟩, ⟨35,7,4,3,3⟩, ⟨36,7,4,3,10⟩, ⟨37,7,4,3,10⟩, ⟨68,7,4,3,1⟩, ⟨35,8,4,3,10⟩, ⟨53,8,4,3,6⟩, ⟨35,9,4,3,10⟩, ⟨44,12,4,3,2⟩, ⟨40,13,4,3,5⟩, ⟨42,13,4,3,3⟩, ⟨23,14,4,3,10⟩, ⟨25,14,4,3,10⟩, ⟨40,14,4,3,3⟩, ⟨36,15,4,3,4⟩, ⟨39,15,4,3,4⟩, ⟨1,17,4,3,10⟩, ⟨18,18,4,3,3⟩, ⟨35,18,4,3,10⟩, ⟨18,19,4,3,5⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,3⟩, ⟨23,20,4,3,7⟩, ⟨74,1,16,10,3⟩]

theorem node181_checked : bitCheck 90 31 bank node181 (53 :: 89 :: 51 :: sites word true) (64 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node179 : Certificate := .split 64 node180 node181

theorem node179_checked : bitCheck 90 31 bank node179 (53 :: 89 :: 51 :: sites word true) (85 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node180_checked, node181_checked⟩

def node183 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨74,1,4,3,1⟩, ⟨86,1,4,3,6⟩, ⟨72,2,4,3,2⟩, ⟨68,3,4,3,5⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨64,5,4,3,2⟩, ⟨74,5,4,3,4⟩, ⟨37,6,4,3,5⟩, ⟨35,7,4,3,1⟩, ⟨37,7,4,3,6⟩, ⟨68,7,4,3,1⟩, ⟨35,8,4,3,6⟩, ⟨37,13,4,3,2⟩, ⟨43,13,4,3,1⟩, ⟨23,14,4,3,6⟩, ⟨36,14,4,3,4⟩, ⟨36,15,4,3,6⟩, ⟨39,15,4,3,2⟩, ⟨23,16,4,3,1⟩, ⟨35,16,4,3,6⟩, ⟨1,17,4,3,6⟩, ⟨23,17,4,3,6⟩, ⟨18,18,4,3,4⟩, ⟨18,19,4,3,4⟩, ⟨23,19,4,3,6⟩, ⟨25,19,4,3,4⟩, ⟨8,27,4,3,6⟩]

theorem node183_checked : bitCheck 90 31 bank node183 (74 :: 89 :: 51 :: sites word true) (53 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node184 : Certificate := .dual 60 [⟨35,1,12,8,60⟩, ⟨76,1,4,3,16⟩, ⟨77,1,4,3,19⟩, ⟨86,1,4,3,58⟩, ⟨80,2,4,3,2⟩, ⟨69,3,4,3,6⟩, ⟨35,4,4,3,60⟩, ⟨36,4,4,3,60⟩, ⟨64,4,4,3,41⟩, ⟨72,5,4,3,1⟩, ⟨37,6,4,3,16⟩, ⟨66,6,4,3,1⟩, ⟨35,7,4,3,23⟩, ⟨36,7,4,3,44⟩, ⟨37,7,4,3,60⟩, ⟨68,7,4,3,16⟩, ⟨35,8,4,3,60⟩, ⟨23,14,4,3,60⟩, ⟨35,14,4,3,20⟩, ⟨36,15,4,3,59⟩, ⟨39,15,4,3,53⟩, ⟨23,16,4,3,44⟩, ⟨35,16,4,3,60⟩, ⟨1,17,4,3,60⟩, ⟨18,18,4,3,7⟩, ⟨25,18,4,3,24⟩, ⟨18,19,4,3,37⟩, ⟨23,19,4,3,36⟩, ⟨25,19,4,3,40⟩, ⟨8,27,4,3,60⟩, ⟨69,3,7,5,1⟩, ⟨64,4,7,5,2⟩, ⟨36,7,7,5,16⟩]

theorem node184_checked : bitCheck 90 31 bank node184 (89 :: 51 :: sites word true) (74 :: 53 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node182 : Certificate := .split 74 node183 node184

theorem node182_checked : bitCheck 90 31 bank node182 (89 :: 51 :: sites word true) (53 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node183_checked, node184_checked⟩

def node178 : Certificate := .split 53 node179 node182

theorem node178_checked : bitCheck 90 31 bank node178 (89 :: 51 :: sites word true) (85 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node179_checked, node182_checked⟩

def node187 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨66,1,4,3,2⟩, ⟨72,2,4,3,1⟩, ⟨69,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨67,5,4,3,3⟩, ⟨71,5,4,3,1⟩, ⟨68,6,4,3,1⟩, ⟨35,7,4,3,3⟩, ⟨37,7,4,3,2⟩, ⟨67,7,4,3,1⟩, ⟨35,8,4,3,3⟩, ⟨64,8,4,3,2⟩, ⟨39,11,4,3,1⟩, ⟨39,12,4,3,2⟩, ⟨43,12,4,3,1⟩, ⟨37,13,4,3,1⟩, ⟨23,14,4,3,3⟩, ⟨25,14,4,3,3⟩, ⟨36,14,4,3,1⟩, ⟨44,14,4,3,1⟩, ⟨36,15,4,3,1⟩, ⟨42,15,4,3,3⟩, ⟨23,16,4,3,2⟩, ⟨35,16,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,2⟩, ⟨18,22,4,3,3⟩]

theorem node187_checked : bitCheck 90 31 bank node187 (67 :: 72 :: 51 :: sites word true) (89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node188 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨72,2,4,3,1⟩, ⟨69,3,4,3,8⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨64,4,4,3,2⟩, ⟨69,5,4,3,2⟩, ⟨72,5,4,3,9⟩, ⟨37,6,4,3,1⟩, ⟨68,6,4,3,2⟩, ⟨35,7,4,3,8⟩, ⟨36,7,4,3,5⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,10⟩, ⟨64,8,4,3,1⟩, ⟨35,9,4,3,9⟩, ⟨39,11,4,3,4⟩, ⟨39,12,4,3,1⟩, ⟨23,13,4,3,1⟩, ⟨40,13,4,3,1⟩, ⟨23,14,4,3,10⟩, ⟨36,14,4,3,1⟩, ⟨44,14,4,3,7⟩, ⟨36,15,4,3,9⟩, ⟨23,16,4,3,9⟩, ⟨40,16,4,3,2⟩, ⟨1,17,4,3,10⟩, ⟨23,17,4,3,5⟩, ⟨18,18,4,3,10⟩, ⟨25,18,4,3,6⟩, ⟨23,20,4,3,9⟩, ⟨18,22,4,3,1⟩, ⟨64,4,7,5,6⟩, ⟨71,1,18,11,1⟩]

theorem node188_checked : bitCheck 90 31 bank node188 (72 :: 51 :: sites word true) (67 :: 89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node186 : Certificate := .split 67 node187 node188

theorem node186_checked : bitCheck 90 31 bank node186 (72 :: 51 :: sites word true) (89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node187_checked, node188_checked⟩

def node190 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨54,1,4,3,1⟩, ⟨76,1,4,3,3⟩, ⟨36,3,7,5,4⟩, ⟨35,4,4,3,4⟩, ⟨39,5,4,3,4⟩, ⟨36,7,4,3,3⟩, ⟨37,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨35,9,4,3,4⟩, ⟨44,10,4,3,4⟩, ⟨44,11,4,3,1⟩, ⟨39,12,4,3,1⟩, ⟨42,12,4,3,1⟩, ⟨43,12,4,3,1⟩, ⟨37,13,4,3,1⟩, ⟨42,13,4,3,2⟩, ⟨40,14,4,3,2⟩, ⟨36,15,4,3,2⟩, ⟨39,15,4,3,4⟩, ⟨35,16,4,3,3⟩, ⟨1,17,4,3,4⟩, ⟨37,17,4,3,4⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,1⟩, ⟨23,21,4,3,4⟩]

theorem node190_checked : bitCheck 90 31 bank node190 (54 :: 51 :: sites word true) (72 :: 89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node192 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨62,2,4,3,1⟩, ⟨82,2,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨37,6,4,3,1⟩, ⟨51,6,4,3,3⟩, ⟨35,7,4,3,2⟩, ⟨36,7,4,3,4⟩, ⟨37,7,4,3,4⟩, ⟨57,7,4,3,1⟩, ⟨62,7,4,3,1⟩, ⟨35,8,4,3,4⟩, ⟨35,9,4,3,2⟩, ⟨57,10,4,3,3⟩, ⟨35,11,4,3,2⟩, ⟨42,11,4,3,2⟩, ⟨25,12,4,3,1⟩, ⟨44,12,4,3,1⟩, ⟨23,14,4,3,4⟩, ⟨36,15,4,3,3⟩, ⟨23,16,4,3,3⟩, ⟨35,16,4,3,1⟩, ⟨1,17,4,3,4⟩, ⟨23,17,4,3,4⟩, ⟨25,18,4,3,3⟩, ⟨18,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨76,2,7,5,2⟩, ⟨75,1,14,9,1⟩]

theorem node192_checked : bitCheck 90 31 bank node192 (57 :: 51 :: sites word true) (54 :: 72 :: 89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node194 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨37,7,4,3,1⟩, ⟨61,7,4,3,1⟩, ⟨67,7,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨53,8,4,3,1⟩, ⟨56,10,4,3,1⟩, ⟨25,12,4,3,1⟩, ⟨23,14,4,3,1⟩, ⟨36,14,4,3,1⟩, ⟨39,16,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨18,22,4,3,1⟩]

theorem node194_checked : bitCheck 90 31 bank node194 (61 :: 51 :: sites word true) (57 :: 54 :: 72 :: 89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node195 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨66,1,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨64,5,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨37,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨35,9,4,3,1⟩, ⟨37,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,1⟩, ⟨36,14,4,3,1⟩, ⟨36,15,4,3,1⟩, ⟨39,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨18,19,4,3,1⟩, ⟨25,19,4,3,1⟩, ⟨18,22,4,3,1⟩, ⟨68,3,7,5,1⟩, ⟨75,1,14,9,1⟩]

theorem node195_checked : bitCheck 90 31 bank node195 (51 :: sites word true) (61 :: 57 :: 54 :: 72 :: 89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by decide +kernel

def node193 : Certificate := .split 61 node194 node195

theorem node193_checked : bitCheck 90 31 bank node193 (51 :: sites word true) (57 :: 54 :: 72 :: 89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node194_checked, node195_checked⟩

def node191 : Certificate := .split 57 node192 node193

theorem node191_checked : bitCheck 90 31 bank node191 (51 :: sites word true) (54 :: 72 :: 89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node192_checked, node193_checked⟩

def node189 : Certificate := .split 54 node190 node191

theorem node189_checked : bitCheck 90 31 bank node189 (51 :: sites word true) (72 :: 89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node190_checked, node191_checked⟩

def node185 : Certificate := .split 72 node186 node189

theorem node185_checked : bitCheck 90 31 bank node185 (51 :: sites word true) (89 :: 85 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node186_checked, node189_checked⟩

def node177 : Certificate := .split 89 node178 node185

theorem node177_checked : bitCheck 90 31 bank node177 (51 :: sites word true) (85 :: 73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node178_checked, node185_checked⟩

def node161 : Certificate := .split 85 node162 node177

theorem node161_checked : bitCheck 90 31 bank node161 (51 :: sites word true) (73 :: 60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node162_checked, node177_checked⟩

def node135 : Certificate := .split 73 node136 node161

theorem node135_checked : bitCheck 90 31 bank node135 (51 :: sites word true) (60 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node136_checked, node161_checked⟩

def node69 : Certificate := .split 60 node70 node135

theorem node69_checked : bitCheck 90 31 bank node69 (51 :: sites word true) (70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node70_checked, node135_checked⟩

def node1 : Certificate := .split 70 node2 node69

theorem node1_checked : bitCheck 90 31 bank node1 (51 :: sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node2_checked, node69_checked⟩

def node199 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨39,5,4,3,1⟩, ⟨53,5,4,3,2⟩, ⟨66,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨35,9,4,3,1⟩, ⟨43,10,4,3,2⟩, ⟨42,11,4,3,2⟩, ⟨44,11,4,3,1⟩, ⟨55,11,4,3,1⟩, ⟨42,12,4,3,1⟩, ⟨37,13,4,3,2⟩, ⟨40,13,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨37,16,4,3,2⟩, ⟨40,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨36,17,4,3,2⟩, ⟨35,18,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨18,22,4,3,1⟩]

theorem node199_checked : bitCheck 90 31 bank node199 (66 :: 53 :: 63 :: sites word true) (51 :: sites word false) = true := by decide +kernel

def node200 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨53,1,4,3,1⟩, ⟨76,1,4,3,1⟩, ⟨77,1,4,3,1⟩, ⟨86,1,4,3,2⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨76,4,4,3,7⟩, ⟨53,5,4,3,10⟩, ⟨37,6,4,3,5⟩, ⟨63,7,4,3,2⟩, ⟨35,9,4,3,9⟩, ⟨43,10,4,3,10⟩, ⟨42,11,4,3,2⟩, ⟨53,12,4,3,2⟩, ⟨37,13,4,3,2⟩, ⟨25,14,4,3,10⟩, ⟨35,14,4,3,5⟩, ⟨36,14,4,3,8⟩, ⟨23,16,4,3,4⟩, ⟨37,16,4,3,10⟩, ⟨40,16,4,3,1⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨23,17,4,3,10⟩, ⟨36,17,4,3,8⟩, ⟨18,18,4,3,9⟩, ⟨25,18,4,3,8⟩, ⟨35,18,4,3,6⟩, ⟨18,19,4,3,8⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,10⟩, ⟨23,20,4,3,10⟩, ⟨18,21,4,3,10⟩, ⟨23,21,4,3,8⟩, ⟨18,22,4,3,1⟩]

theorem node200_checked : bitCheck 90 31 bank node200 (53 :: 63 :: sites word true) (66 :: 51 :: sites word false) = true := by decide +kernel

def node198 : Certificate := .split 66 node199 node200

theorem node198_checked : bitCheck 90 31 bank node198 (53 :: 63 :: sites word true) (51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node199_checked, node200_checked⟩

def node204 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨70,1,4,3,2⟩, ⟨69,2,4,3,2⟩, ⟨64,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨66,4,4,3,2⟩, ⟨58,5,4,3,2⟩, ⟨56,7,4,3,1⟩, ⟨63,7,4,3,1⟩, ⟨63,8,4,3,2⟩, ⟨37,13,4,3,2⟩, ⟨42,14,4,3,1⟩, ⟨43,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨37,17,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,2⟩]

theorem node204_checked : bitCheck 90 31 bank node204 (70 :: 71 :: 73 :: 63 :: sites word true) (53 :: 51 :: sites word false) = true := by decide +kernel

def node206 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨71,2,4,3,1⟩, ⟨60,3,4,3,1⟩, ⟨71,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨58,5,4,3,1⟩, ⟨74,5,4,3,1⟩, ⟨67,6,4,3,2⟩, ⟨55,8,4,3,3⟩, ⟨63,8,4,3,3⟩, ⟨56,10,4,3,1⟩, ⟨44,12,4,3,1⟩, ⟨37,13,4,3,1⟩, ⟨43,14,4,3,1⟩, ⟨43,15,4,3,2⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨37,17,4,3,1⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,3⟩, ⟨18,19,4,3,1⟩, ⟨25,19,4,3,3⟩, ⟨23,20,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,2⟩, ⟨69,2,7,5,1⟩, ⟨36,7,7,5,2⟩, ⟨63,1,18,11,1⟩]

theorem node206_checked : bitCheck 90 31 bank node206 (79 :: 71 :: 73 :: 63 :: sites word true) (70 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node207 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨71,1,4,3,8⟩, ⟨84,1,4,3,8⟩, ⟨67,2,4,3,13⟩, ⟨71,2,4,3,21⟩, ⟨78,3,4,3,3⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,18⟩, ⟨73,4,4,3,3⟩, ⟨56,5,4,3,11⟩, ⟨58,5,4,3,6⟩, ⟨63,5,4,3,11⟩, ⟨66,7,4,3,13⟩, ⟨44,10,4,3,11⟩, ⟨56,11,4,3,3⟩, ⟨37,13,4,3,18⟩, ⟨43,14,4,3,13⟩, ⟨39,15,4,3,3⟩, ⟨43,15,4,3,18⟩, ⟨23,16,4,3,24⟩, ⟨1,17,4,3,18⟩, ⟨8,17,4,3,24⟩, ⟨23,17,4,3,5⟩, ⟨18,18,4,3,10⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,5⟩, ⟨25,19,4,3,24⟩, ⟨23,20,4,3,24⟩, ⟨18,21,4,3,18⟩, ⟨23,21,4,3,16⟩, ⟨18,22,4,3,3⟩, ⟨1,24,4,3,24⟩, ⟨8,27,4,3,21⟩, ⟨61,2,7,5,8⟩, ⟨36,7,7,5,6⟩, ⟨36,4,14,9,6⟩]

theorem node207_checked : bitCheck 90 31 bank node207 (71 :: 73 :: 63 :: sites word true) (79 :: 70 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node205 : Certificate := .split 79 node206 node207

theorem node205_checked : bitCheck 90 31 bank node205 (71 :: 73 :: 63 :: sites word true) (70 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node206_checked, node207_checked⟩

def node203 : Certificate := .split 70 node204 node205

theorem node203_checked : bitCheck 90 31 bank node203 (71 :: 73 :: 63 :: sites word true) (53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node204_checked, node205_checked⟩

def node210 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨72,1,4,3,1⟩, ⟨84,1,4,3,2⟩, ⟨63,3,4,3,3⟩, ⟨64,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨60,4,4,3,1⟩, ⟨73,4,4,3,1⟩, ⟨63,5,4,3,2⟩, ⟨36,7,4,3,1⟩, ⟨63,7,4,3,1⟩, ⟨64,8,4,3,1⟩, ⟨43,12,4,3,2⟩, ⟨37,13,4,3,2⟩, ⟨44,14,4,3,3⟩, ⟨25,15,4,3,1⟩, ⟨42,15,4,3,1⟩, ⟨40,16,4,3,2⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,1⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,3⟩, ⟨23,20,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,3⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,3⟩, ⟨72,1,7,5,1⟩]

theorem node210_checked : bitCheck 90 31 bank node210 (72 :: 86 :: 73 :: 63 :: sites word true) (71 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node212 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨75,1,4,3,2⟩, ⟨76,1,4,3,3⟩, ⟨84,1,4,3,6⟩, ⟨60,3,4,3,1⟩, ⟨67,3,4,3,2⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨69,4,4,3,3⟩, ⟨63,5,4,3,8⟩, ⟨67,6,4,3,2⟩, ⟨60,9,4,3,2⟩, ⟨56,10,4,3,1⟩, ⟨56,11,4,3,1⟩, ⟨42,12,4,3,6⟩, ⟨43,12,4,3,2⟩, ⟨36,14,4,3,8⟩, ⟨25,15,4,3,6⟩, ⟨39,15,4,3,2⟩, ⟨43,15,4,3,8⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨23,17,4,3,8⟩, ⟨18,19,4,3,6⟩, ⟨23,19,4,3,8⟩, ⟨25,19,4,3,8⟩, ⟨23,20,4,3,8⟩, ⟨18,21,4,3,5⟩, ⟨23,21,4,3,8⟩, ⟨18,22,4,3,1⟩, ⟨1,24,4,3,8⟩, ⟨8,27,4,3,7⟩]

theorem node212_checked : bitCheck 90 31 bank node212 (78 :: 86 :: 73 :: 63 :: sites word true) (72 :: 71 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node213 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨85,1,4,3,3⟩, ⟨73,2,4,3,1⟩, ⟨64,3,4,3,3⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨58,5,4,3,3⟩, ⟨67,6,4,3,1⟩, ⟨66,7,4,3,1⟩, ⟨44,11,4,3,3⟩, ⟨44,12,4,3,1⟩, ⟨37,13,4,3,4⟩, ⟨25,15,4,3,1⟩, ⟨39,15,4,3,4⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,4⟩, ⟨23,17,4,3,4⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,4⟩, ⟨23,20,4,3,4⟩, ⟨18,21,4,3,4⟩, ⟨23,21,4,3,4⟩, ⟨1,24,4,3,4⟩, ⟨8,27,4,3,4⟩]

theorem node213_checked : bitCheck 90 31 bank node213 (86 :: 73 :: 63 :: sites word true) (78 :: 72 :: 71 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node211 : Certificate := .split 78 node212 node213

theorem node211_checked : bitCheck 90 31 bank node211 (86 :: 73 :: 63 :: sites word true) (72 :: 71 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node212_checked, node213_checked⟩

def node209 : Certificate := .split 72 node210 node211

theorem node209_checked : bitCheck 90 31 bank node209 (86 :: 73 :: 63 :: sites word true) (71 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node210_checked, node211_checked⟩

def node215 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨63,1,4,3,4⟩, ⟨60,3,4,3,2⟩, ⟨63,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨73,4,4,3,2⟩, ⟨63,5,4,3,4⟩, ⟨37,6,7,5,2⟩, ⟨67,6,4,3,2⟩, ⟨63,7,4,3,2⟩, ⟨66,7,4,3,4⟩, ⟨37,13,4,3,4⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨43,15,4,3,4⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,4⟩, ⟨23,17,4,3,4⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,4⟩, ⟨25,19,4,3,4⟩, ⟨23,20,4,3,4⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,4⟩]

theorem node215_checked : bitCheck 90 31 bank node215 (66 :: 73 :: 63 :: sites word true) (86 :: 71 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node217 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨63,2,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨60,4,4,3,1⟩, ⟨65,4,4,3,1⟩, ⟨73,4,4,3,2⟩, ⟨63,5,4,3,2⟩, ⟨64,5,4,3,2⟩, ⟨67,6,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨37,13,4,3,3⟩, ⟨25,15,4,3,3⟩, ⟨39,15,4,3,3⟩, ⟨42,15,4,3,2⟩, ⟨43,15,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,1⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨23,20,4,3,3⟩, ⟨18,21,4,3,1⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,3⟩]

theorem node217_checked : bitCheck 90 31 bank node217 (69 :: 73 :: 63 :: sites word true) (66 :: 86 :: 71 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node218 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨62,1,4,3,1⟩, ⟨55,3,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,5⟩, ⟨73,4,4,3,1⟩, ⟨50,5,4,3,1⟩, ⟨63,5,4,3,5⟩, ⟨67,6,4,3,4⟩, ⟨63,7,4,3,5⟩, ⟨65,8,4,3,1⟩, ⟨44,10,4,3,2⟩, ⟨55,10,4,3,1⟩, ⟨54,11,4,3,1⟩, ⟨43,12,4,3,2⟩, ⟨37,13,4,3,4⟩, ⟨36,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨42,15,4,3,2⟩, ⟨43,15,4,3,5⟩, ⟨1,17,4,3,5⟩, ⟨8,17,4,3,6⟩, ⟨23,17,4,3,4⟩, ⟨18,18,4,3,3⟩, ⟨18,19,4,3,5⟩, ⟨23,19,4,3,5⟩, ⟨25,19,4,3,6⟩, ⟨23,20,4,3,6⟩, ⟨18,21,4,3,4⟩, ⟨1,24,4,3,6⟩, ⟨8,27,4,3,5⟩, ⟨36,4,14,9,1⟩]

theorem node218_checked : bitCheck 90 31 bank node218 (73 :: 63 :: sites word true) (69 :: 66 :: 86 :: 71 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node216 : Certificate := .split 69 node217 node218

theorem node216_checked : bitCheck 90 31 bank node216 (73 :: 63 :: sites word true) (66 :: 86 :: 71 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node217_checked, node218_checked⟩

def node214 : Certificate := .split 66 node215 node216

theorem node214_checked : bitCheck 90 31 bank node214 (73 :: 63 :: sites word true) (86 :: 71 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node215_checked, node216_checked⟩

def node208 : Certificate := .split 86 node209 node214

theorem node208_checked : bitCheck 90 31 bank node208 (73 :: 63 :: sites word true) (71 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node209_checked, node214_checked⟩

def node202 : Certificate := .split 71 node203 node208

theorem node202_checked : bitCheck 90 31 bank node202 (73 :: 63 :: sites word true) (53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node203_checked, node208_checked⟩

def node223 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨84,1,4,3,1⟩, ⟨75,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨37,6,4,3,2⟩, ⟨60,9,4,3,1⟩, ⟨55,10,4,3,1⟩, ⟨58,10,4,3,2⟩, ⟨44,11,4,3,2⟩, ⟨43,12,4,3,2⟩, ⟨37,13,4,3,2⟩, ⟨36,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨23,16,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨8,27,4,3,2⟩]

theorem node223_checked : bitCheck 90 31 bank node223 (55 :: 50 :: 78 :: 75 :: 63 :: sites word true) (73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node224 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨85,1,4,3,1⟩, ⟨69,3,4,3,1⟩, ⟨75,3,4,3,4⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨63,4,4,3,4⟩, ⟨66,4,4,3,1⟩, ⟨70,5,4,3,1⟩, ⟨68,6,4,3,1⟩, ⟨36,7,4,3,4⟩, ⟨42,8,4,3,1⟩, ⟨60,9,4,3,3⟩, ⟨40,10,4,3,1⟩, ⟨58,10,4,3,3⟩, ⟨52,11,4,3,2⟩, ⟨42,12,4,3,2⟩, ⟨37,13,4,3,4⟩, ⟨35,14,4,3,4⟩, ⟨36,14,4,3,4⟩, ⟨35,15,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,4⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,4⟩, ⟨18,19,4,3,4⟩, ⟨25,19,4,3,4⟩, ⟨23,20,4,3,4⟩, ⟨23,21,4,3,2⟩, ⟨8,27,4,3,4⟩]

theorem node224_checked : bitCheck 90 31 bank node224 (50 :: 78 :: 75 :: 63 :: sites word true) (55 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node222 : Certificate := .split 55 node223 node224

theorem node222_checked : bitCheck 90 31 bank node222 (50 :: 78 :: 75 :: 63 :: sites word true) (73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node223_checked, node224_checked⟩

def node226 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨75,1,4,3,2⟩, ⟨54,3,4,3,1⟩, ⟨75,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨63,4,4,3,1⟩, ⟨39,5,4,3,2⟩, ⟨70,5,4,3,1⟩, ⟨57,6,4,3,1⟩, ⟨63,8,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨44,10,4,3,2⟩, ⟨58,10,4,3,2⟩, ⟨42,12,4,3,2⟩, ⟨43,12,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨8,27,4,3,2⟩]

theorem node226_checked : bitCheck 90 31 bank node226 (54 :: 78 :: 75 :: 63 :: sites word true) (50 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node228 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨63,1,4,3,7⟩, ⟨75,1,4,3,15⟩, ⟨85,1,4,3,7⟩, ⟨86,1,4,3,3⟩, ⟨75,3,4,3,16⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨63,4,4,3,14⟩, ⟨60,5,4,3,2⟩, ⟨70,5,4,3,8⟩, ⟨37,6,4,3,11⟩, ⟨57,6,4,3,1⟩, ⟨64,7,4,3,1⟩, ⟨64,8,4,3,7⟩, ⟨40,9,4,3,1⟩, ⟨60,9,4,3,6⟩, ⟨58,10,4,3,15⟩, ⟨25,12,4,3,1⟩, ⟨23,13,4,3,3⟩, ⟨25,15,4,3,5⟩, ⟨1,17,4,3,16⟩, ⟨8,17,4,3,16⟩, ⟨23,17,4,3,15⟩, ⟨25,18,4,3,15⟩, ⟨18,19,4,3,16⟩, ⟨25,19,4,3,16⟩, ⟨23,20,4,3,16⟩, ⟨23,21,4,3,6⟩, ⟨8,27,4,3,13⟩, ⟨60,3,7,5,8⟩, ⟨63,1,18,11,1⟩]

theorem node228_checked : bitCheck 90 31 bank node228 (88 :: 78 :: 75 :: 63 :: sites word true) (54 :: 50 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node229 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨63,1,4,3,1⟩, ⟨75,1,4,3,8⟩, ⟨77,1,4,3,2⟩, ⟨78,1,4,3,1⟩, ⟨84,1,4,3,1⟩, ⟨75,3,4,3,4⟩, ⟨78,3,4,3,5⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨64,4,4,3,1⟩, ⟨70,5,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨64,7,4,3,7⟩, ⟨63,8,4,3,3⟩, ⟨40,9,4,3,9⟩, ⟨58,9,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨25,15,4,3,9⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨23,17,4,3,10⟩, ⟨25,18,4,3,4⟩, ⟨18,19,4,3,10⟩, ⟨23,19,4,3,6⟩, ⟨25,19,4,3,10⟩, ⟨23,20,4,3,10⟩, ⟨23,21,4,3,9⟩, ⟨8,27,4,3,10⟩, ⟨60,3,7,5,9⟩]

theorem node229_checked : bitCheck 90 31 bank node229 (78 :: 75 :: 63 :: sites word true) (88 :: 54 :: 50 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node227 : Certificate := .split 88 node228 node229

theorem node227_checked : bitCheck 90 31 bank node227 (78 :: 75 :: 63 :: sites word true) (54 :: 50 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node228_checked, node229_checked⟩

def node225 : Certificate := .split 54 node226 node227

theorem node225_checked : bitCheck 90 31 bank node225 (78 :: 75 :: 63 :: sites word true) (50 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node226_checked, node227_checked⟩

def node221 : Certificate := .split 50 node222 node225

theorem node221_checked : bitCheck 90 31 bank node221 (78 :: 75 :: 63 :: sites word true) (73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node222_checked, node225_checked⟩

def node231 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨85,1,4,3,1⟩, ⟨86,1,4,3,2⟩, ⟨61,2,4,3,1⟩, ⟨55,3,4,3,2⟩, ⟨63,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨63,4,4,3,1⟩, ⟨63,6,4,3,1⟩, ⟨54,7,4,3,2⟩, ⟨63,7,4,3,2⟩, ⟨42,8,4,3,1⟩, ⟨55,10,4,3,1⟩, ⟨25,12,4,3,3⟩, ⟨37,13,4,3,2⟩, ⟨43,14,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,2⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,3⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨23,20,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,1⟩, ⟨60,1,18,11,1⟩]

theorem node231_checked : bitCheck 90 31 bank node231 (61 :: 75 :: 63 :: sites word true) (78 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node234 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨85,1,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨68,6,4,3,1⟩, ⟨37,9,4,3,1⟩, ⟨44,11,4,3,1⟩, ⟨43,12,4,3,1⟩, ⟨37,13,4,3,1⟩, ⟨44,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨39,15,4,3,1⟩, ⟨23,16,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨25,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node234_checked : bitCheck 90 31 bank node234 (55 :: 86 :: 75 :: 63 :: sites word true) (61 :: 78 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node235 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨85,1,4,3,2⟩, ⟨86,1,4,3,2⟩, ⟨64,2,4,3,2⟩, ⟨75,2,4,3,1⟩, ⟨60,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨63,4,4,3,1⟩, ⟨67,4,4,3,3⟩, ⟨39,5,4,3,1⟩, ⟨70,5,4,3,2⟩, ⟨57,6,4,3,2⟩, ⟨68,6,4,3,2⟩, ⟨57,9,4,3,1⟩, ⟨44,10,4,3,2⟩, ⟨37,13,4,3,4⟩, ⟨35,14,4,3,3⟩, ⟨44,14,4,3,4⟩, ⟨39,15,4,3,1⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,4⟩, ⟨18,19,4,3,4⟩, ⟨25,19,4,3,4⟩, ⟨23,20,4,3,4⟩, ⟨18,21,4,3,3⟩, ⟨23,21,4,3,4⟩, ⟨18,22,4,3,2⟩, ⟨8,27,4,3,2⟩]

theorem node235_checked : bitCheck 90 31 bank node235 (86 :: 75 :: 63 :: sites word true) (55 :: 61 :: 78 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node233 : Certificate := .split 55 node234 node235

theorem node233_checked : bitCheck 90 31 bank node233 (86 :: 75 :: 63 :: sites word true) (61 :: 78 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node234_checked, node235_checked⟩

def node237 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨63,2,4,3,3⟩, ⟨60,3,4,3,2⟩, ⟨63,3,4,3,1⟩, ⟨36,4,4,3,3⟩, ⟨60,4,4,3,1⟩, ⟨64,5,4,3,2⟩, ⟨69,5,4,3,1⟩, ⟨70,5,4,3,3⟩, ⟨57,6,4,3,3⟩, ⟨69,6,4,3,3⟩, ⟨25,11,4,3,3⟩, ⟨37,13,4,3,3⟩, ⟨35,14,4,3,3⟩, ⟨39,15,4,3,2⟩, ⟨23,16,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨18,18,4,3,1⟩, ⟨18,19,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨23,20,4,3,3⟩, ⟨8,27,4,3,3⟩]

theorem node237_checked : bitCheck 90 31 bank node237 (69 :: 75 :: 63 :: sites word true) (86 :: 61 :: 78 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node239 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨63,4,4,3,1⟩, ⟨70,5,4,3,1⟩, ⟨74,5,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨43,7,4,3,1⟩, ⟨67,7,4,3,1⟩, ⟨42,8,4,3,2⟩, ⟨63,8,4,3,1⟩, ⟨40,10,4,3,1⟩, ⟨55,10,4,3,1⟩, ⟨37,13,4,3,2⟩, ⟨42,13,4,3,1⟩, ⟨35,14,4,3,2⟩, ⟨35,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,1⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node239_checked : bitCheck 90 31 bank node239 (50 :: 75 :: 63 :: sites word true) (69 :: 86 :: 61 :: 78 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node240 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨63,1,4,3,1⟩, ⟨65,1,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,3⟩, ⟨39,5,4,3,2⟩, ⟨70,5,4,3,1⟩, ⟨63,7,4,3,1⟩, ⟨63,8,4,3,3⟩, ⟨58,9,4,3,1⟩, ⟨55,10,4,3,1⟩, ⟨25,11,4,3,2⟩, ⟨55,11,4,3,1⟩, ⟨35,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨18,18,4,3,1⟩, ⟨18,19,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨23,20,4,3,3⟩, ⟨18,21,4,3,3⟩, ⟨8,27,4,3,3⟩, ⟨64,4,7,5,2⟩]

theorem node240_checked : bitCheck 90 31 bank node240 (75 :: 63 :: sites word true) (50 :: 69 :: 86 :: 61 :: 78 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node238 : Certificate := .split 50 node239 node240

theorem node238_checked : bitCheck 90 31 bank node238 (75 :: 63 :: sites word true) (69 :: 86 :: 61 :: 78 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node239_checked, node240_checked⟩

def node236 : Certificate := .split 69 node237 node238

theorem node236_checked : bitCheck 90 31 bank node236 (75 :: 63 :: sites word true) (86 :: 61 :: 78 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node237_checked, node238_checked⟩

def node232 : Certificate := .split 86 node233 node236

theorem node232_checked : bitCheck 90 31 bank node232 (75 :: 63 :: sites word true) (61 :: 78 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node233_checked, node236_checked⟩

def node230 : Certificate := .split 61 node231 node232

theorem node230_checked : bitCheck 90 31 bank node230 (75 :: 63 :: sites word true) (78 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node231_checked, node232_checked⟩

def node220 : Certificate := .split 78 node221 node230

theorem node220_checked : bitCheck 90 31 bank node220 (75 :: 63 :: sites word true) (73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node221_checked, node230_checked⟩

def node243 : Certificate := .dual 60 [⟨35,1,12,8,60⟩, ⟨67,1,4,3,7⟩, ⟨84,1,4,3,26⟩, ⟨85,1,4,3,27⟩, ⟨58,3,4,3,16⟩, ⟨35,4,4,3,60⟩, ⟨36,4,4,3,60⟩, ⟨60,4,4,3,14⟩, ⟨77,4,4,3,7⟩, ⟨64,5,4,3,8⟩, ⟨74,5,4,3,6⟩, ⟨36,7,4,3,60⟩, ⟨42,8,4,3,30⟩, ⟨63,8,4,3,7⟩, ⟨64,8,4,3,28⟩, ⟨40,9,4,3,7⟩, ⟨44,10,4,3,45⟩, ⟨39,11,4,3,6⟩, ⟨44,12,4,3,2⟩, ⟨37,13,4,3,60⟩, ⟨42,13,4,3,7⟩, ⟨36,14,4,3,60⟩, ⟨44,14,4,3,7⟩, ⟨35,15,4,3,30⟩, ⟨39,15,4,3,15⟩, ⟨23,16,4,3,53⟩, ⟨40,16,4,3,5⟩, ⟨1,17,4,3,60⟩, ⟨8,17,4,3,60⟩, ⟨25,18,4,3,38⟩, ⟨25,19,4,3,60⟩, ⟨23,20,4,3,60⟩, ⟨18,21,4,3,46⟩, ⟨18,22,4,3,13⟩, ⟨8,27,4,3,47⟩, ⟨63,1,7,5,30⟩, ⟨35,7,7,5,53⟩]

theorem node243_checked : bitCheck 90 31 bank node243 (64 :: 50 :: 63 :: sites word true) (75 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node245 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨84,1,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨77,4,4,3,1⟩, ⟨50,5,4,3,1⟩, ⟨37,6,4,3,2⟩, ⟨44,6,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨50,8,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨58,10,4,3,1⟩, ⟨44,11,4,3,1⟩, ⟨43,12,4,3,2⟩, ⟨37,13,4,3,2⟩, ⟨42,13,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨23,16,4,3,2⟩, ⟨40,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨23,21,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node245_checked : bitCheck 90 31 bank node245 (55 :: 50 :: 63 :: sites word true) (64 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node246 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨66,1,4,3,4⟩, ⟨68,1,4,3,1⟩, ⟨84,1,4,3,7⟩, ⟨63,2,4,3,4⟩, ⟨68,3,4,3,1⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨66,4,4,3,3⟩, ⟨69,5,4,3,7⟩, ⟨35,7,4,3,1⟩, ⟨36,7,4,3,16⟩, ⟨67,7,4,3,3⟩, ⟨42,8,4,3,8⟩, ⟨63,8,4,3,9⟩, ⟨40,10,4,3,3⟩, ⟨58,10,4,3,8⟩, ⟨39,11,4,3,5⟩, ⟨56,11,4,3,5⟩, ⟨37,13,4,3,16⟩, ⟨35,14,4,3,7⟩, ⟨35,15,4,3,3⟩, ⟨1,17,4,3,16⟩, ⟨8,17,4,3,16⟩, ⟨37,17,4,3,5⟩, ⟨18,18,4,3,11⟩, ⟨23,19,4,3,11⟩, ⟨25,19,4,3,16⟩, ⟨23,20,4,3,16⟩, ⟨18,21,4,3,13⟩, ⟨23,21,4,3,9⟩, ⟨18,22,4,3,3⟩, ⟨8,27,4,3,11⟩, ⟨44,6,7,5,2⟩, ⟨35,7,7,5,8⟩]

theorem node246_checked : bitCheck 90 31 bank node246 (50 :: 63 :: sites word true) (55 :: 64 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node244 : Certificate := .split 55 node245 node246

theorem node244_checked : bitCheck 90 31 bank node244 (50 :: 63 :: sites word true) (64 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node245_checked, node246_checked⟩

def node242 : Certificate := .split 64 node243 node244

theorem node242_checked : bitCheck 90 31 bank node242 (50 :: 63 :: sites word true) (75 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node243_checked, node244_checked⟩

def node248 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨85,1,4,3,1⟩, ⟨54,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,3⟩, ⟨39,5,4,3,3⟩, ⟨56,7,4,3,1⟩, ⟨63,8,4,3,1⟩, ⟨58,9,4,3,2⟩, ⟨44,10,4,3,3⟩, ⟨57,10,4,3,1⟩, ⟨25,11,4,3,1⟩, ⟨43,11,4,3,1⟩, ⟨42,12,4,3,3⟩, ⟨44,12,4,3,2⟩, ⟨42,13,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨37,17,4,3,2⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,3⟩, ⟨23,20,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨8,27,4,3,3⟩]

theorem node248_checked : bitCheck 90 31 bank node248 (54 :: 63 :: sites word true) (50 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node251 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨68,1,4,3,1⟩, ⟨63,3,4,3,1⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨77,4,4,3,1⟩, ⟨66,5,4,3,1⟩, ⟨35,7,4,3,2⟩, ⟨63,8,4,3,2⟩, ⟨58,9,4,3,2⟩, ⟨58,10,4,3,3⟩, ⟨42,13,4,3,6⟩, ⟨43,14,4,3,1⟩, ⟨44,14,4,3,2⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨23,17,4,3,5⟩, ⟨25,18,4,3,3⟩, ⟨23,19,4,3,3⟩, ⟨25,19,4,3,5⟩, ⟨23,20,4,3,5⟩, ⟨18,21,4,3,6⟩, ⟨23,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,5⟩, ⟨63,1,7,5,3⟩, ⟨64,4,7,5,2⟩, ⟨35,7,7,5,4⟩, ⟨63,1,26,15,1⟩]

theorem node251_checked : bitCheck 90 31 bank node251 (81 :: 68 :: 63 :: sites word true) (54 :: 50 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node252 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨66,1,4,3,1⟩, ⟨67,1,4,3,1⟩, ⟨84,1,4,3,3⟩, ⟨85,1,4,3,1⟩, ⟨63,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨60,4,4,3,3⟩, ⟨68,4,4,3,1⟩, ⟨60,8,4,3,5⟩, ⟨63,8,4,3,2⟩, ⟨58,9,4,3,1⟩, ⟨58,10,4,3,7⟩, ⟨44,12,4,3,5⟩, ⟨35,14,4,3,5⟩, ⟨40,15,4,3,2⟩, ⟨42,15,4,3,1⟩, ⟨23,16,4,3,6⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨23,17,4,3,7⟩, ⟨25,18,4,3,6⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,8⟩, ⟨23,20,4,3,8⟩, ⟨23,21,4,3,3⟩, ⟨8,27,4,3,8⟩, ⟨63,1,7,5,5⟩, ⟨66,2,7,5,1⟩, ⟨35,7,7,5,3⟩]

theorem node252_checked : bitCheck 90 31 bank node252 (68 :: 63 :: sites word true) (81 :: 54 :: 50 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node250 : Certificate := .split 81 node251 node252

theorem node250_checked : bitCheck 90 31 bank node250 (68 :: 63 :: sites word true) (54 :: 50 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node251_checked, node252_checked⟩

def node254 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨63,2,4,3,1⟩, ⟨72,2,4,3,1⟩, ⟨63,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨74,5,4,3,1⟩, ⟨64,7,4,3,1⟩, ⟨64,8,4,3,1⟩, ⟨58,9,4,3,1⟩, ⟨35,14,4,3,1⟩, ⟨44,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨42,15,4,3,2⟩, ⟨23,16,4,3,1⟩, ⟨40,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,1⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,1⟩, ⟨35,7,7,5,1⟩]

theorem node254_checked : bitCheck 90 31 bank node254 (72 :: 63 :: sites word true) (68 :: 54 :: 50 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node255 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨63,1,4,3,2⟩, ⟨77,1,4,3,1⟩, ⟨78,1,4,3,2⟩, ⟨85,1,4,3,2⟩, ⟨86,1,4,3,2⟩, ⟨63,2,4,3,2⟩, ⟨55,3,4,3,1⟩, ⟨58,3,4,3,1⟩, ⟨60,3,4,3,4⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨76,4,4,3,2⟩, ⟨58,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨64,7,4,3,1⟩, ⟨58,9,4,3,3⟩, ⟨23,16,4,3,5⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨23,17,4,3,6⟩, ⟨25,18,4,3,3⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,6⟩, ⟨23,20,4,3,6⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨18,22,4,3,2⟩, ⟨8,27,4,3,4⟩, ⟨35,7,7,5,5⟩]

theorem node255_checked : bitCheck 90 31 bank node255 (63 :: sites word true) (72 :: 68 :: 54 :: 50 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by decide +kernel

def node253 : Certificate := .split 72 node254 node255

theorem node253_checked : bitCheck 90 31 bank node253 (63 :: sites word true) (68 :: 54 :: 50 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node254_checked, node255_checked⟩

def node249 : Certificate := .split 68 node250 node253

theorem node249_checked : bitCheck 90 31 bank node249 (63 :: sites word true) (54 :: 50 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node250_checked, node253_checked⟩

def node247 : Certificate := .split 54 node248 node249

theorem node247_checked : bitCheck 90 31 bank node247 (63 :: sites word true) (50 :: 75 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node248_checked, node249_checked⟩

def node241 : Certificate := .split 50 node242 node247

theorem node241_checked : bitCheck 90 31 bank node241 (63 :: sites word true) (75 :: 73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node242_checked, node247_checked⟩

def node219 : Certificate := .split 75 node220 node241

theorem node219_checked : bitCheck 90 31 bank node219 (63 :: sites word true) (73 :: 53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node220_checked, node241_checked⟩

def node201 : Certificate := .split 73 node202 node219

theorem node201_checked : bitCheck 90 31 bank node201 (63 :: sites word true) (53 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node202_checked, node219_checked⟩

def node197 : Certificate := .split 53 node198 node201

theorem node197_checked : bitCheck 90 31 bank node197 (63 :: sites word true) (51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node198_checked, node201_checked⟩

def node260 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨39,5,4,3,3⟩, ⟨37,6,4,3,3⟩, ⟨35,7,4,3,3⟩, ⟨36,7,4,3,2⟩, ⟨42,8,4,3,1⟩, ⟨40,9,4,3,2⟩, ⟨57,9,4,3,1⟩, ⟨42,11,4,3,3⟩, ⟨25,12,4,3,3⟩, ⟨23,13,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨18,21,4,3,3⟩, ⟨23,21,4,3,3⟩, ⟨68,1,22,13,2⟩, ⟨66,1,24,14,1⟩]

theorem node260_checked : bitCheck 90 31 bank node260 (75 :: 49 :: 84 :: 86 :: sites word true) (63 :: 51 :: sites word false) = true := by decide +kernel

def node261 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨83,1,4,3,4⟩, ⟨84,1,4,3,6⟩, ⟨86,1,4,3,5⟩, ⟨64,2,4,3,3⟩, ⟨82,2,4,3,6⟩, ⟨77,3,4,3,6⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨39,5,4,3,16⟩, ⟨69,5,4,3,7⟩, ⟨37,6,4,3,16⟩, ⟨58,6,4,3,2⟩, ⟨35,7,4,3,16⟩, ⟨36,7,4,3,9⟩, ⟨36,8,7,5,4⟩, ⟨40,9,4,3,7⟩, ⟨39,10,4,3,4⟩, ⟨40,10,4,3,1⟩, ⟨25,12,4,3,16⟩, ⟨23,13,4,3,16⟩, ⟨40,13,4,3,4⟩, ⟨44,13,4,3,1⟩, ⟨25,14,4,3,5⟩, ⟨44,14,4,3,7⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,12⟩, ⟨8,17,4,3,12⟩, ⟨35,18,4,3,6⟩, ⟨18,21,4,3,11⟩, ⟨23,21,4,3,16⟩, ⟨1,24,4,3,12⟩, ⟨36,7,7,5,6⟩, ⟨64,2,12,8,5⟩, ⟨76,1,14,9,1⟩, ⟨66,1,24,14,4⟩]

theorem node261_checked : bitCheck 90 31 bank node261 (49 :: 84 :: 86 :: sites word true) (75 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node259 : Certificate := .split 75 node260 node261

theorem node259_checked : bitCheck 90 31 bank node259 (49 :: 84 :: 86 :: sites word true) (63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node260_checked, node261_checked⟩

def node266 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨73,1,4,3,2⟩, ⟨83,1,4,3,2⟩, ⟨86,1,4,3,2⟩, ⟨74,2,7,5,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨61,5,4,3,2⟩, ⟨69,5,4,3,1⟩, ⟨36,7,4,3,3⟩, ⟨42,8,4,3,3⟩, ⟨36,8,7,5,1⟩, ⟨44,10,4,3,2⟩, ⟨56,10,4,3,3⟩, ⟨39,11,4,3,1⟩, ⟨44,11,4,3,2⟩, ⟨50,12,4,3,3⟩, ⟨40,13,4,3,1⟩, ⟨25,14,4,3,2⟩, ⟨25,15,4,3,1⟩, ⟨39,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,3⟩, ⟨64,2,7,5,1⟩, ⟨66,1,24,14,1⟩]

theorem node266_checked : bitCheck 90 31 bank node266 (76 :: 50 :: 66 :: 74 :: 84 :: 86 :: sites word true) (49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node267 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨83,1,4,3,10⟩, ⟨84,1,4,3,8⟩, ⟨64,2,4,3,5⟩, ⟨82,2,4,3,18⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,24⟩, ⟨68,5,4,3,5⟩, ⟨74,5,4,3,11⟩, ⟨68,6,4,3,5⟩, ⟨36,7,4,3,24⟩, ⟨66,7,4,3,10⟩, ⟨42,8,4,3,24⟩, ⟨40,10,4,3,6⟩, ⟨44,10,4,3,6⟩, ⟨39,11,4,3,18⟩, ⟨44,11,4,3,15⟩, ⟨50,12,4,3,24⟩, ⟨25,14,4,3,18⟩, ⟨36,14,4,3,13⟩, ⟨42,14,4,3,6⟩, ⟨39,15,4,3,18⟩, ⟨23,16,4,3,9⟩, ⟨1,17,4,3,24⟩, ⟨8,17,4,3,24⟩, ⟨25,18,4,3,6⟩, ⟨35,18,4,3,6⟩, ⟨18,19,4,3,18⟩, ⟨18,21,4,3,18⟩, ⟨23,21,4,3,24⟩, ⟨68,3,7,5,3⟩, ⟨66,1,24,14,6⟩]

theorem node267_checked : bitCheck 90 31 bank node267 (50 :: 66 :: 74 :: 84 :: 86 :: sites word true) (76 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node265 : Certificate := .split 76 node266 node267

theorem node265_checked : bitCheck 90 31 bank node265 (50 :: 66 :: 74 :: 84 :: 86 :: sites word true) (49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node266_checked, node267_checked⟩

def node269 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨73,1,4,3,1⟩, ⟨83,1,4,3,2⟩, ⟨86,1,4,3,2⟩, ⟨55,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨74,4,4,3,1⟩, ⟨69,5,4,3,1⟩, ⟨66,6,4,3,1⟩, ⟨68,6,4,3,2⟩, ⟨55,9,4,3,1⟩, ⟨44,10,4,3,1⟩, ⟨56,10,4,3,1⟩, ⟨44,11,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨44,14,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨23,16,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨18,22,4,3,2⟩]

theorem node269_checked : bitCheck 90 31 bank node269 (55 :: 66 :: 74 :: 84 :: 86 :: sites word true) (50 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node270 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨83,1,4,3,3⟩, ⟨84,1,4,3,2⟩, ⟨86,1,4,3,1⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨74,4,4,3,3⟩, ⟨36,8,7,5,4⟩, ⟨53,8,4,3,3⟩, ⟨58,8,4,3,2⟩, ⟨60,9,4,3,2⟩, ⟨44,10,4,3,12⟩, ⟨56,10,4,3,1⟩, ⟨25,14,4,3,5⟩, ⟨42,14,4,3,5⟩, ⟨44,14,4,3,5⟩, ⟨43,15,4,3,5⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,12⟩, ⟨23,17,4,3,12⟩, ⟨25,18,4,3,5⟩, ⟨35,18,4,3,3⟩, ⟨18,19,4,3,5⟩, ⟨23,19,4,3,3⟩, ⟨18,21,4,3,5⟩, ⟨23,21,4,3,12⟩, ⟨18,22,4,3,12⟩, ⟨68,3,7,5,1⟩, ⟨71,3,7,5,1⟩, ⟨66,1,24,14,7⟩]

theorem node270_checked : bitCheck 90 31 bank node270 (66 :: 74 :: 84 :: 86 :: sites word true) (55 :: 50 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node268 : Certificate := .split 55 node269 node270

theorem node268_checked : bitCheck 90 31 bank node268 (66 :: 74 :: 84 :: 86 :: sites word true) (50 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node269_checked, node270_checked⟩

def node264 : Certificate := .split 50 node265 node268

theorem node264_checked : bitCheck 90 31 bank node264 (66 :: 74 :: 84 :: 86 :: sites word true) (49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node265_checked, node268_checked⟩

def node273 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨83,1,4,3,4⟩, ⟨84,1,4,3,9⟩, ⟨86,1,4,3,4⟩, ⟨82,2,4,3,6⟩, ⟨74,3,4,3,1⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨74,4,4,3,7⟩, ⟨69,5,4,3,7⟩, ⟨74,5,4,3,4⟩, ⟨55,6,4,3,10⟩, ⟨53,7,4,3,16⟩, ⟨60,7,4,3,13⟩, ⟨36,8,4,3,3⟩, ⟨36,8,7,5,13⟩, ⟨40,10,4,3,10⟩, ⟨44,10,4,3,10⟩, ⟨36,14,4,3,6⟩, ⟨42,14,4,3,3⟩, ⟨44,14,4,3,13⟩, ⟨39,15,4,3,6⟩, ⟨43,15,4,3,3⟩, ⟨23,16,4,3,6⟩, ⟨8,17,4,3,16⟩, ⟨23,17,4,3,16⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,13⟩, ⟨23,19,4,3,4⟩, ⟨23,21,4,3,16⟩, ⟨18,22,4,3,16⟩, ⟨71,3,7,5,7⟩, ⟨67,1,22,13,3⟩]

theorem node273_checked : bitCheck 90 31 bank node273 (67 :: 60 :: 74 :: 84 :: 86 :: sites word true) (66 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node274 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨83,1,4,3,6⟩, ⟨84,1,4,3,9⟩, ⟨86,1,4,3,6⟩, ⟨82,2,4,3,3⟩, ⟨74,3,4,3,6⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,15⟩, ⟨74,4,4,3,12⟩, ⟨69,5,4,3,6⟩, ⟨73,5,4,3,3⟩, ⟨74,5,4,3,9⟩, ⟨68,6,4,3,1⟩, ⟨36,8,4,3,1⟩, ⟨36,8,7,5,14⟩, ⟨53,8,4,3,9⟩, ⟨35,9,4,3,7⟩, ⟨40,10,4,3,16⟩, ⟨44,10,4,3,15⟩, ⟨47,13,4,3,10⟩, ⟨44,14,4,3,14⟩, ⟨39,15,4,3,1⟩, ⟨43,15,4,3,2⟩, ⟨23,16,4,3,16⟩, ⟨8,17,4,3,16⟩, ⟨23,17,4,3,16⟩, ⟨18,19,4,3,15⟩, ⟨23,19,4,3,7⟩, ⟨18,21,4,3,15⟩, ⟨23,21,4,3,16⟩, ⟨18,22,4,3,9⟩, ⟨36,4,14,9,1⟩, ⟨72,1,18,11,1⟩]

theorem node274_checked : bitCheck 90 31 bank node274 (60 :: 74 :: 84 :: 86 :: sites word true) (67 :: 66 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node272 : Certificate := .split 67 node273 node274

theorem node272_checked : bitCheck 90 31 bank node272 (60 :: 74 :: 84 :: 86 :: sites word true) (66 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node273_checked, node274_checked⟩

def node276 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨81,1,4,3,3⟩, ⟨83,1,4,3,1⟩, ⟨84,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨82,2,4,3,1⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨69,4,4,3,2⟩, ⟨77,4,4,3,2⟩, ⟨35,5,4,3,4⟩, ⟨71,5,4,3,4⟩, ⟨74,5,4,3,1⟩, ⟨44,10,4,3,4⟩, ⟨42,13,4,3,4⟩, ⟨25,14,4,3,6⟩, ⟨36,14,4,3,2⟩, ⟨42,14,4,3,2⟩, ⟨44,14,4,3,4⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,2⟩, ⟨43,15,4,3,2⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨23,17,4,3,6⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,4⟩, ⟨23,19,4,3,4⟩, ⟨23,21,4,3,6⟩, ⟨18,22,4,3,6⟩, ⟨68,1,22,13,2⟩]

theorem node276_checked : bitCheck 90 31 bank node276 (81 :: 74 :: 84 :: 86 :: sites word true) (60 :: 66 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node277 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨73,1,4,3,1⟩, ⟨83,1,4,3,1⟩, ⟨84,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨74,2,7,5,1⟩, ⟨68,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨74,5,4,3,1⟩, ⟨44,10,4,3,1⟩, ⟨39,11,4,3,1⟩, ⟨43,13,4,3,1⟩, ⟨25,14,4,3,2⟩, ⟨36,14,4,3,1⟩, ⟨44,14,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨23,21,4,3,2⟩, ⟨18,22,4,3,2⟩, ⟨68,3,7,5,1⟩]

theorem node277_checked : bitCheck 90 31 bank node277 (74 :: 84 :: 86 :: sites word true) (81 :: 60 :: 66 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node275 : Certificate := .split 81 node276 node277

theorem node275_checked : bitCheck 90 31 bank node275 (74 :: 84 :: 86 :: sites word true) (60 :: 66 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node276_checked, node277_checked⟩

def node271 : Certificate := .split 60 node272 node275

theorem node271_checked : bitCheck 90 31 bank node271 (74 :: 84 :: 86 :: sites word true) (66 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node272_checked, node275_checked⟩

def node263 : Certificate := .split 66 node264 node271

theorem node263_checked : bitCheck 90 31 bank node263 (74 :: 84 :: 86 :: sites word true) (49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node264_checked, node271_checked⟩

def node280 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨68,1,4,3,1⟩, ⟨81,1,4,3,1⟩, ⟨83,1,4,3,2⟩, ⟨84,1,4,3,2⟩, ⟨86,1,4,3,2⟩, ⟨67,2,4,3,1⟩, ⟨71,2,4,3,3⟩, ⟨82,2,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨56,5,4,3,1⟩, ⟨61,5,4,3,3⟩, ⟨71,6,4,3,1⟩, ⟨54,7,4,3,1⟩, ⟨36,8,7,5,1⟩, ⟨25,14,4,3,3⟩, ⟨40,14,4,3,1⟩, ⟨42,14,4,3,3⟩, ⟨44,14,4,3,4⟩, ⟨39,15,4,3,2⟩, ⟨23,16,4,3,4⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,4⟩, ⟨25,18,4,3,4⟩, ⟨35,18,4,3,1⟩, ⟨23,19,4,3,4⟩, ⟨18,21,4,3,3⟩, ⟨23,21,4,3,4⟩, ⟨18,22,4,3,4⟩, ⟨36,7,7,5,4⟩]

theorem node280_checked : bitCheck 90 31 bank node280 (61 :: 71 :: 84 :: 86 :: sites word true) (74 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node281 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨84,1,4,3,4⟩, ⟨80,2,4,3,4⟩, ⟨64,3,4,3,2⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨71,5,4,3,1⟩, ⟨71,6,4,3,4⟩, ⟨36,7,4,3,2⟩, ⟨36,8,7,5,3⟩, ⟨40,13,4,3,4⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,2⟩, ⟨44,14,4,3,4⟩, ⟨39,15,4,3,4⟩, ⟨43,15,4,3,2⟩, ⟨23,16,4,3,6⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,6⟩, ⟨37,17,4,3,2⟩, ⟨18,19,4,3,4⟩, ⟨18,21,4,3,3⟩, ⟨23,21,4,3,6⟩, ⟨18,22,4,3,6⟩, ⟨36,7,7,5,4⟩, ⟨66,1,24,14,2⟩]

theorem node281_checked : bitCheck 90 31 bank node281 (71 :: 84 :: 86 :: sites word true) (61 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node279 : Certificate := .split 61 node280 node281

theorem node279_checked : bitCheck 90 31 bank node279 (71 :: 84 :: 86 :: sites word true) (74 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node280_checked, node281_checked⟩

def node285 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨81,1,4,3,1⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨77,4,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨35,9,4,3,1⟩, ⟨42,11,4,3,1⟩, ⟨40,13,4,3,1⟩, ⟨42,13,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨42,14,4,3,1⟩, ⟨44,14,4,3,1⟩, ⟨39,15,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨25,17,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨23,21,4,3,1⟩]

theorem node285_checked : bitCheck 90 31 bank node285 (81 :: 53 :: 58 :: 84 :: 86 :: sites word true) (71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node286 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨55,1,4,3,2⟩, ⟨76,1,4,3,1⟩, ⟨83,1,4,3,7⟩, ⟨84,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨80,2,4,3,8⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨68,5,4,3,1⟩, ⟨36,7,4,3,6⟩, ⟨36,8,7,5,7⟩, ⟨53,8,4,3,1⟩, ⟨35,9,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨42,11,4,3,6⟩, ⟨44,11,4,3,6⟩, ⟨42,12,4,3,2⟩, ⟨25,14,4,3,8⟩, ⟨36,14,4,3,2⟩, ⟨42,14,4,3,3⟩, ⟨44,14,4,3,8⟩, ⟨39,15,4,3,6⟩, ⟨43,15,4,3,7⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,8⟩, ⟨36,17,4,3,5⟩, ⟨25,18,4,3,7⟩, ⟨18,19,4,3,2⟩, ⟨23,21,4,3,8⟩, ⟨8,27,4,3,7⟩]

theorem node286_checked : bitCheck 90 31 bank node286 (53 :: 58 :: 84 :: 86 :: sites word true) (81 :: 71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node284 : Certificate := .split 81 node285 node286

theorem node284_checked : bitCheck 90 31 bank node284 (53 :: 58 :: 84 :: 86 :: sites word true) (71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node285_checked, node286_checked⟩

def node288 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨75,1,4,3,2⟩, ⟨83,1,4,3,1⟩, ⟨84,1,4,3,5⟩, ⟨73,2,4,3,3⟩, ⟨80,2,4,3,2⟩, ⟨58,3,4,3,7⟩, ⟨75,3,4,3,2⟩, ⟨80,3,4,3,4⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨75,4,4,3,1⟩, ⟨36,7,4,3,3⟩, ⟨68,7,4,3,4⟩, ⟨42,8,4,3,3⟩, ⟨36,8,7,5,3⟩, ⟨57,9,4,3,5⟩, ⟨40,10,4,3,1⟩, ⟨58,10,4,3,1⟩, ⟨43,12,4,3,1⟩, ⟨36,14,4,3,1⟩, ⟨44,14,4,3,8⟩, ⟨25,15,4,3,7⟩, ⟨39,15,4,3,8⟩, ⟨43,15,4,3,5⟩, ⟨1,17,4,3,5⟩, ⟨8,17,4,3,8⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,8⟩, ⟨18,21,4,3,4⟩, ⟨23,21,4,3,8⟩, ⟨18,22,4,3,8⟩, ⟨75,1,14,9,2⟩]

theorem node288_checked : bitCheck 90 31 bank node288 (75 :: 58 :: 84 :: 86 :: sites word true) (53 :: 71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node289 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨83,1,4,3,1⟩, ⟨84,1,4,3,5⟩, ⟨86,1,4,3,1⟩, ⟨64,2,4,3,3⟩, ⟨80,2,4,3,4⟩, ⟨58,3,4,3,6⟩, ⟨80,3,4,3,2⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨68,5,4,3,3⟩, ⟨36,7,4,3,10⟩, ⟨36,8,7,5,4⟩, ⟨55,9,4,3,2⟩, ⟨56,10,4,3,1⟩, ⟨44,11,4,3,6⟩, ⟨56,11,4,3,2⟩, ⟨43,12,4,3,2⟩, ⟨42,14,4,3,6⟩, ⟨44,14,4,3,10⟩, ⟨25,15,4,3,1⟩, ⟨39,15,4,3,10⟩, ⟨43,15,4,3,5⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,10⟩, ⟨25,18,4,3,4⟩, ⟨18,21,4,3,6⟩, ⟨23,21,4,3,10⟩, ⟨18,22,4,3,9⟩, ⟨8,27,4,3,1⟩, ⟨76,1,14,9,4⟩]

theorem node289_checked : bitCheck 90 31 bank node289 (58 :: 84 :: 86 :: sites word true) (75 :: 53 :: 71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node287 : Certificate := .split 75 node288 node289

theorem node287_checked : bitCheck 90 31 bank node287 (58 :: 84 :: 86 :: sites word true) (53 :: 71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node288_checked, node289_checked⟩

def node283 : Certificate := .split 53 node284 node287

theorem node283_checked : bitCheck 90 31 bank node283 (58 :: 84 :: 86 :: sites word true) (71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node284_checked, node287_checked⟩

def node291 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨75,1,4,3,1⟩, ⟨81,1,4,3,1⟩, ⟨82,1,4,3,3⟩, ⟨84,1,4,3,1⟩, ⟨80,2,4,3,4⟩, ⟨82,2,4,3,4⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨72,5,4,3,3⟩, ⟨64,6,4,3,2⟩, ⟨66,6,4,3,1⟩, ⟨36,7,4,3,4⟩, ⟨68,7,4,3,3⟩, ⟨36,8,7,5,1⟩, ⟨55,9,4,3,2⟩, ⟨56,10,4,3,1⟩, ⟨42,12,4,3,2⟩, ⟨43,13,4,3,2⟩, ⟨25,14,4,3,4⟩, ⟨42,14,4,3,1⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,2⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,4⟩, ⟨25,18,4,3,4⟩, ⟨18,21,4,3,3⟩, ⟨23,21,4,3,4⟩, ⟨18,22,4,3,3⟩, ⟨8,27,4,3,1⟩]

theorem node291_checked : bitCheck 90 31 bank node291 (82 :: 84 :: 86 :: sites word true) (58 :: 71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node292 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨75,1,4,3,2⟩, ⟨83,1,4,3,2⟩, ⟨84,1,4,3,4⟩, ⟨86,1,4,3,2⟩, ⟨64,3,4,3,1⟩, ⟨80,3,4,3,2⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨68,5,4,3,2⟩, ⟨66,6,4,3,2⟩, ⟨36,7,4,3,6⟩, ⟨42,11,4,3,1⟩, ⟨44,11,4,3,4⟩, ⟨25,14,4,3,5⟩, ⟨42,14,4,3,3⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,6⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨25,18,4,3,6⟩, ⟨18,19,4,3,3⟩, ⟨18,21,4,3,6⟩, ⟨23,21,4,3,6⟩, ⟨18,22,4,3,4⟩, ⟨8,27,4,3,2⟩, ⟨64,4,7,5,4⟩]

theorem node292_checked : bitCheck 90 31 bank node292 (84 :: 86 :: sites word true) (82 :: 58 :: 71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node290 : Certificate := .split 82 node291 node292

theorem node290_checked : bitCheck 90 31 bank node290 (84 :: 86 :: sites word true) (58 :: 71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node291_checked, node292_checked⟩

def node282 : Certificate := .split 58 node283 node290

theorem node282_checked : bitCheck 90 31 bank node282 (84 :: 86 :: sites word true) (71 :: 74 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node283_checked, node290_checked⟩

def node278 : Certificate := .split 71 node279 node282

theorem node278_checked : bitCheck 90 31 bank node278 (84 :: 86 :: sites word true) (74 :: 49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node279_checked, node282_checked⟩

def node262 : Certificate := .split 74 node263 node278

theorem node262_checked : bitCheck 90 31 bank node262 (84 :: 86 :: sites word true) (49 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node263_checked, node278_checked⟩

def node258 : Certificate := .split 49 node259 node262

theorem node258_checked : bitCheck 90 31 bank node258 (84 :: 86 :: sites word true) (63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node259_checked, node262_checked⟩

def node297 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨83,2,4,3,1⟩, ⟨44,3,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨74,4,4,3,2⟩, ⟨70,6,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨42,8,4,3,1⟩, ⟨53,8,4,3,2⟩, ⟨35,9,4,3,2⟩, ⟨55,9,4,3,1⟩, ⟨56,10,4,3,1⟩, ⟨39,11,4,3,1⟩, ⟨42,11,4,3,1⟩, ⟨50,11,4,3,1⟩, ⟨25,12,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨40,14,4,3,2⟩, ⟨43,15,4,3,1⟩, ⟨23,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨36,17,4,3,1⟩, ⟨25,18,4,3,2⟩, ⟨35,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩]

theorem node297_checked : bitCheck 90 31 bank node297 (61 :: 50 :: 82 :: 53 :: 86 :: sites word true) (84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node298 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨85,1,4,3,5⟩, ⟨86,1,4,3,1⟩, ⟨44,3,4,3,8⟩, ⟨73,3,4,3,3⟩, ⟨77,3,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨74,4,4,3,8⟩, ⟨37,6,4,3,3⟩, ⟨70,6,4,3,2⟩, ⟨36,7,4,3,8⟩, ⟨35,9,4,3,8⟩, ⟨56,10,4,3,3⟩, ⟨42,11,4,3,8⟩, ⟨40,13,4,3,5⟩, ⟨43,13,4,3,5⟩, ⟨25,14,4,3,8⟩, ⟨40,14,4,3,8⟩, ⟨44,14,4,3,8⟩, ⟨25,15,4,3,4⟩, ⟨23,16,4,3,1⟩, ⟨37,16,4,3,3⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨36,17,4,3,2⟩, ⟨35,18,4,3,7⟩, ⟨18,21,4,3,8⟩, ⟨23,21,4,3,8⟩, ⟨1,24,4,3,5⟩]

theorem node298_checked : bitCheck 90 31 bank node298 (50 :: 82 :: 53 :: 86 :: sites word true) (61 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node296 : Certificate := .split 61 node297 node298

theorem node296_checked : bitCheck 90 31 bank node296 (50 :: 82 :: 53 :: 86 :: sites word true) (84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node297_checked, node298_checked⟩

def node300 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨70,4,4,3,1⟩, ⟨70,6,4,3,1⟩, ⟨35,9,4,3,1⟩, ⟨42,11,4,3,1⟩, ⟨40,13,4,3,1⟩, ⟨44,13,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨40,14,4,3,1⟩, ⟨44,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,1⟩, ⟨36,17,4,3,1⟩, ⟨35,18,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨1,24,4,3,1⟩]

theorem node300_checked : bitCheck 90 31 bank node300 (70 :: 82 :: 53 :: 86 :: sites word true) (50 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node301 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨76,1,4,3,3⟩, ⟨85,1,4,3,10⟩, ⟨86,1,4,3,8⟩, ⟨76,2,4,3,13⟩, ⟨83,2,4,3,6⟩, ⟨77,3,4,3,11⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,24⟩, ⟨68,5,4,3,1⟩, ⟨73,5,4,3,6⟩, ⟨35,9,4,3,24⟩, ⟨56,10,4,3,8⟩, ⟨42,11,4,3,24⟩, ⟨44,11,4,3,10⟩, ⟨25,12,4,3,7⟩, ⟨42,12,4,3,1⟩, ⟨40,13,4,3,4⟩, ⟨43,13,4,3,16⟩, ⟨25,14,4,3,24⟩, ⟨40,14,4,3,23⟩, ⟨44,14,4,3,24⟩, ⟨23,16,4,3,14⟩, ⟨37,16,4,3,8⟩, ⟨1,17,4,3,24⟩, ⟨8,17,4,3,24⟩, ⟨23,17,4,3,24⟩, ⟨25,18,4,3,17⟩, ⟨35,18,4,3,10⟩, ⟨18,21,4,3,24⟩, ⟨23,21,4,3,24⟩, ⟨1,24,4,3,17⟩]

theorem node301_checked : bitCheck 90 31 bank node301 (82 :: 53 :: 86 :: sites word true) (70 :: 50 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node299 : Certificate := .split 70 node300 node301

theorem node299_checked : bitCheck 90 31 bank node299 (82 :: 53 :: 86 :: sites word true) (50 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node300_checked, node301_checked⟩

def node295 : Certificate := .split 50 node296 node299

theorem node295_checked : bitCheck 90 31 bank node295 (82 :: 53 :: 86 :: sites word true) (84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node296_checked, node299_checked⟩

def node303 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨86,1,4,3,2⟩, ⟨77,3,4,3,6⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨56,4,4,3,1⟩, ⟨64,4,4,3,4⟩, ⟨39,5,4,3,4⟩, ⟨68,5,4,3,2⟩, ⟨37,6,4,3,1⟩, ⟨35,7,4,3,3⟩, ⟨36,7,4,3,2⟩, ⟨35,9,4,3,8⟩, ⟨44,10,4,3,2⟩, ⟨56,10,4,3,4⟩, ⟨42,11,4,3,8⟩, ⟨44,11,4,3,2⟩, ⟨40,13,4,3,2⟩, ⟨42,13,4,3,1⟩, ⟨25,14,4,3,8⟩, ⟨36,14,4,3,6⟩, ⟨44,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨43,15,4,3,6⟩, ⟨23,16,4,3,2⟩, ⟨37,16,4,3,8⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨23,17,4,3,6⟩, ⟨36,17,4,3,6⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,6⟩, ⟨35,18,4,3,6⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,7⟩, ⟨23,21,4,3,8⟩]

theorem node303_checked : bitCheck 90 31 bank node303 (64 :: 53 :: 86 :: sites word true) (82 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node304 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨74,1,4,3,3⟩, ⟨75,1,4,3,2⟩, ⟨86,1,4,3,3⟩, ⟨77,3,4,3,3⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨39,5,4,3,6⟩, ⟨68,5,4,3,3⟩, ⟨73,5,4,3,4⟩, ⟨37,6,4,3,2⟩, ⟨68,6,4,3,7⟩, ⟨36,7,4,3,10⟩, ⟨35,9,4,3,10⟩, ⟨56,10,4,3,5⟩, ⟨44,11,4,3,2⟩, ⟨25,12,4,3,2⟩, ⟨42,12,4,3,1⟩, ⟨40,13,4,3,2⟩, ⟨25,14,4,3,10⟩, ⟨44,14,4,3,7⟩, ⟨25,15,4,3,3⟩, ⟨43,15,4,3,3⟩, ⟨23,16,4,3,3⟩, ⟨37,16,4,3,10⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨36,17,4,3,7⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,8⟩, ⟨35,18,4,3,7⟩, ⟨18,19,4,3,5⟩, ⟨18,21,4,3,10⟩, ⟨23,21,4,3,10⟩]

theorem node304_checked : bitCheck 90 31 bank node304 (53 :: 86 :: sites word true) (64 :: 82 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node302 : Certificate := .split 64 node303 node304

theorem node302_checked : bitCheck 90 31 bank node302 (53 :: 86 :: sites word true) (82 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node303_checked, node304_checked⟩

def node294 : Certificate := .split 82 node295 node302

theorem node294_checked : bitCheck 90 31 bank node294 (53 :: 86 :: sites word true) (84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node295_checked, node302_checked⟩

def node310 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨74,1,4,3,2⟩, ⟨86,1,4,3,2⟩, ⟨68,3,4,3,2⟩, ⟨74,3,4,3,2⟩, ⟨79,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨74,4,4,3,2⟩, ⟨37,6,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨67,7,4,3,2⟩, ⟨42,8,4,3,1⟩, ⟨40,10,4,3,2⟩, ⟨44,10,4,3,2⟩, ⟨39,11,4,3,2⟩, ⟨44,11,4,3,1⟩, ⟨50,12,4,3,2⟩, ⟨43,13,4,3,2⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨1,24,4,3,1⟩]

theorem node310_checked : bitCheck 90 31 bank node310 (77 :: 74 :: 88 :: 82 :: 50 :: 86 :: sites word true) (53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node311 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨73,1,4,3,6⟩, ⟨86,1,4,3,8⟩, ⟨66,3,4,3,1⟩, ⟨79,3,4,3,8⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨74,4,4,3,8⟩, ⟨37,6,4,3,2⟩, ⟨68,6,4,3,8⟩, ⟨70,6,4,3,2⟩, ⟨36,7,4,3,8⟩, ⟨67,7,4,3,8⟩, ⟨42,8,4,3,7⟩, ⟨40,10,4,3,6⟩, ⟨44,10,4,3,8⟩, ⟨49,11,4,3,2⟩, ⟨50,11,4,3,6⟩, ⟨25,12,4,3,2⟩, ⟨50,12,4,3,8⟩, ⟨43,13,4,3,7⟩, ⟨44,14,4,3,1⟩, ⟨23,16,4,3,6⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨18,19,4,3,1⟩, ⟨23,21,4,3,8⟩, ⟨1,24,4,3,2⟩]

theorem node311_checked : bitCheck 90 31 bank node311 (74 :: 88 :: 82 :: 50 :: 86 :: sites word true) (77 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node309 : Certificate := .split 77 node310 node311

theorem node309_checked : bitCheck 90 31 bank node309 (74 :: 88 :: 82 :: 50 :: 86 :: sites word true) (53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node310_checked, node311_checked⟩

def node313 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨85,1,4,3,1⟩, ⟨80,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨55,7,4,3,1⟩, ⟨39,11,4,3,1⟩, ⟨44,11,4,3,1⟩, ⟨43,12,4,3,1⟩, ⟨36,14,4,3,1⟩, ⟨40,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨23,16,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨23,21,4,3,1⟩]

theorem node313_checked : bitCheck 90 31 bank node313 (55 :: 88 :: 82 :: 50 :: 86 :: sites word true) (74 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node315 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨66,1,4,3,1⟩, ⟨86,1,4,3,2⟩, ⟨76,2,4,3,1⟩, ⟨77,3,4,3,2⟩, ⟨79,3,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨70,6,4,3,1⟩, ⟨36,7,4,3,3⟩, ⟨42,8,4,3,2⟩, ⟨64,8,4,3,2⟩, ⟨40,10,4,3,1⟩, ⟨23,13,4,3,2⟩, ⟨43,13,4,3,1⟩, ⟨36,14,4,3,1⟩, ⟨40,14,4,3,1⟩, ⟨35,15,4,3,3⟩, ⟨37,15,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,3⟩, ⟨37,17,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,1⟩, ⟨67,1,22,13,1⟩]

theorem node315_checked : bitCheck 90 31 bank node315 (80 :: 88 :: 82 :: 50 :: 86 :: sites word true) (55 :: 74 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node316 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨71,4,4,3,1⟩, ⟨67,5,4,3,2⟩, ⟨70,6,4,3,2⟩, ⟨36,7,4,3,2⟩, ⟨61,7,4,3,1⟩, ⟨42,8,4,3,2⟩, ⟨43,13,4,3,2⟩, ⟨36,14,4,3,2⟩, ⟨40,14,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨37,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,2⟩, ⟨82,1,7,5,1⟩]

theorem node316_checked : bitCheck 90 31 bank node316 (88 :: 82 :: 50 :: 86 :: sites word true) (80 :: 55 :: 74 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node314 : Certificate := .split 80 node315 node316

theorem node314_checked : bitCheck 90 31 bank node314 (88 :: 82 :: 50 :: 86 :: sites word true) (55 :: 74 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node315_checked, node316_checked⟩

def node312 : Certificate := .split 55 node313 node314

theorem node312_checked : bitCheck 90 31 bank node312 (88 :: 82 :: 50 :: 86 :: sites word true) (74 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node313_checked, node314_checked⟩

def node308 : Certificate := .split 74 node309 node312

theorem node308_checked : bitCheck 90 31 bank node308 (88 :: 82 :: 50 :: 86 :: sites word true) (53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node309_checked, node312_checked⟩

def node318 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨79,1,4,3,4⟩, ⟨76,3,4,3,6⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨71,4,4,3,2⟩, ⟨75,4,4,3,2⟩, ⟨39,5,4,3,1⟩, ⟨64,5,4,3,1⟩, ⟨72,5,4,3,4⟩, ⟨35,7,4,3,1⟩, ⟨36,7,4,3,8⟩, ⟨42,8,4,3,6⟩, ⟨40,10,4,3,6⟩, ⟨44,10,4,3,1⟩, ⟨43,12,4,3,6⟩, ⟨50,12,4,3,2⟩, ⟨43,13,4,3,5⟩, ⟨36,14,4,3,6⟩, ⟨40,14,4,3,6⟩, ⟨44,14,4,3,2⟩, ⟨23,16,4,3,2⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨25,18,4,3,8⟩, ⟨18,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,8⟩, ⟨1,24,4,3,6⟩, ⟨8,27,4,3,6⟩, ⟨71,3,7,5,2⟩, ⟨66,1,22,13,2⟩]

theorem node318_checked : bitCheck 90 31 bank node318 (79 :: 82 :: 50 :: 86 :: sites word true) (88 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node320 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨74,1,4,3,1⟩, ⟨71,2,4,3,3⟩, ⟨83,2,4,3,4⟩, ⟨77,3,4,3,4⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨74,4,4,3,3⟩, ⟨58,6,4,3,1⟩, ⟨69,6,4,3,2⟩, ⟨36,7,4,3,8⟩, ⟨42,8,4,3,8⟩, ⟨40,9,4,3,2⟩, ⟨58,9,4,3,4⟩, ⟨40,10,4,3,2⟩, ⟨25,12,4,3,2⟩, ⟨50,12,4,3,4⟩, ⟨43,13,4,3,6⟩, ⟨36,14,4,3,5⟩, ⟨40,14,4,3,8⟩, ⟨44,14,4,3,8⟩, ⟨25,15,4,3,3⟩, ⟨23,16,4,3,3⟩, ⟨39,16,4,3,2⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,4⟩, ⟨18,21,4,3,6⟩, ⟨23,21,4,3,8⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,4⟩, ⟨58,3,7,5,2⟩]

theorem node320_checked : bitCheck 90 31 bank node320 (58 :: 82 :: 50 :: 86 :: sites word true) (79 :: 88 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node321 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨66,1,4,3,7⟩, ⟨74,1,4,3,2⟩, ⟨83,2,4,3,15⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,24⟩, ⟨39,5,4,3,8⟩, ⟨61,5,4,3,1⟩, ⟨67,5,4,3,6⟩, ⟨72,5,4,3,1⟩, ⟨64,6,4,3,8⟩, ⟨36,7,4,3,24⟩, ⟨62,7,4,3,1⟩, ⟨61,8,4,3,1⟩, ⟨40,10,4,3,8⟩, ⟨56,10,4,3,3⟩, ⟨39,11,4,3,2⟩, ⟨44,11,4,3,5⟩, ⟨50,12,4,3,14⟩, ⟨43,13,4,3,7⟩, ⟨36,14,4,3,16⟩, ⟨40,14,4,3,9⟩, ⟨23,16,4,3,15⟩, ⟨1,17,4,3,24⟩, ⟨8,17,4,3,24⟩, ⟨18,18,4,3,7⟩, ⟨18,19,4,3,14⟩, ⟨23,19,4,3,16⟩, ⟨18,21,4,3,16⟩, ⟨23,21,4,3,24⟩, ⟨1,24,4,3,12⟩, ⟨8,27,4,3,9⟩, ⟨37,6,7,5,4⟩, ⟨66,1,22,13,8⟩]

theorem node321_checked : bitCheck 90 31 bank node321 (82 :: 50 :: 86 :: sites word true) (58 :: 79 :: 88 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node319 : Certificate := .split 58 node320 node321

theorem node319_checked : bitCheck 90 31 bank node319 (82 :: 50 :: 86 :: sites word true) (79 :: 88 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node320_checked, node321_checked⟩

def node317 : Certificate := .split 79 node318 node319

theorem node317_checked : bitCheck 90 31 bank node317 (82 :: 50 :: 86 :: sites word true) (88 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node318_checked, node319_checked⟩

def node307 : Certificate := .split 88 node308 node317

theorem node307_checked : bitCheck 90 31 bank node307 (82 :: 50 :: 86 :: sites word true) (53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node308_checked, node317_checked⟩

def node325 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,2⟩, ⟨74,2,4,3,1⟩, ⟨77,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨68,4,4,3,1⟩, ⟨68,6,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨42,8,4,3,2⟩, ⟨64,8,4,3,1⟩, ⟨40,10,4,3,2⟩, ⟨43,12,4,3,2⟩, ⟨36,14,4,3,1⟩, ⟨35,15,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,17,4,3,2⟩, ⟨37,17,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,2⟩]

theorem node325_checked : bitCheck 90 31 bank node325 (80 :: 60 :: 88 :: 50 :: 86 :: sites word true) (82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node327 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨66,1,4,3,2⟩, ⟨74,1,4,3,1⟩, ⟨85,1,4,3,3⟩, ⟨86,1,4,3,1⟩, ⟨54,2,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨39,5,4,3,4⟩, ⟨68,5,4,3,1⟩, ⟨73,5,4,3,2⟩, ⟨36,7,4,3,4⟩, ⟨54,7,4,3,1⟩, ⟨62,7,4,3,1⟩, ⟨36,8,4,3,4⟩, ⟨61,8,4,3,1⟩, ⟨40,10,4,3,4⟩, ⟨44,10,4,3,3⟩, ⟨43,11,4,3,1⟩, ⟨44,11,4,3,2⟩, ⟨43,12,4,3,2⟩, ⟨36,14,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨8,17,4,3,4⟩, ⟨37,17,4,3,4⟩, ⟨18,18,4,3,4⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨18,21,4,3,4⟩, ⟨23,21,4,3,3⟩, ⟨8,27,4,3,3⟩]

theorem node327_checked : bitCheck 90 31 bank node327 (54 :: 60 :: 88 :: 50 :: 86 :: sites word true) (80 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node328 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨66,1,4,3,3⟩, ⟨74,1,4,3,2⟩, ⟨85,1,4,3,3⟩, ⟨86,1,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨60,4,4,3,1⟩, ⟨73,5,4,3,1⟩, ⟨37,6,4,3,2⟩, ⟨71,6,4,3,2⟩, ⟨36,7,4,3,4⟩, ⟨62,7,4,3,1⟩, ⟨36,8,4,3,4⟩, ⟨42,8,4,3,1⟩, ⟨58,9,4,3,1⟩, ⟨40,10,4,3,4⟩, ⟨50,12,4,3,2⟩, ⟨36,14,4,3,3⟩, ⟨44,14,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨23,16,4,3,2⟩, ⟨40,16,4,3,2⟩, ⟨8,17,4,3,4⟩, ⟨25,18,4,3,4⟩, ⟨18,19,4,3,2⟩, ⟨18,21,4,3,4⟩, ⟨23,21,4,3,4⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,1⟩]

theorem node328_checked : bitCheck 90 31 bank node328 (60 :: 88 :: 50 :: 86 :: sites word true) (54 :: 80 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node326 : Certificate := .split 54 node327 node328

theorem node326_checked : bitCheck 90 31 bank node326 (60 :: 88 :: 50 :: 86 :: sites word true) (80 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node327_checked, node328_checked⟩

def node324 : Certificate := .split 80 node325 node326

theorem node324_checked : bitCheck 90 31 bank node324 (60 :: 88 :: 50 :: 86 :: sites word true) (82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node325_checked, node326_checked⟩

def node330 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,2⟩, ⟨77,3,4,3,1⟩, ⟨80,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨39,5,4,3,2⟩, ⟨71,5,4,3,1⟩, ⟨44,6,7,5,1⟩, ⟨36,7,4,3,2⟩, ⟨42,8,4,3,1⟩, ⟨64,8,4,3,1⟩, ⟨43,12,4,3,1⟩, ⟨36,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨35,15,4,3,2⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,2⟩, ⟨18,17,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨8,27,4,3,1⟩, ⟨66,1,16,10,1⟩]

theorem node330_checked : bitCheck 90 31 bank node330 (80 :: 88 :: 50 :: 86 :: sites word true) (60 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node332 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨67,1,4,3,1⟩, ⟨85,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨77,2,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨39,5,4,3,2⟩, ⟨36,7,4,3,2⟩, ⟨54,7,4,3,1⟩, ⟨62,7,4,3,1⟩, ⟨67,7,4,3,1⟩, ⟨44,10,4,3,1⟩, ⟨56,10,4,3,1⟩, ⟨42,12,4,3,1⟩, ⟨36,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨43,15,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨37,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨23,21,4,3,2⟩, ⟨8,27,4,3,1⟩]

theorem node332_checked : bitCheck 90 31 bank node332 (54 :: 88 :: 50 :: 86 :: sites word true) (80 :: 60 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node333 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨71,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨62,7,4,3,1⟩, ⟨67,7,4,3,1⟩, ⟨42,8,4,3,1⟩, ⟨42,13,4,3,1⟩, ⟨36,14,4,3,2⟩, ⟨44,14,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,1⟩, ⟨23,21,4,3,2⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,1⟩, ⟨66,1,12,8,1⟩]

theorem node333_checked : bitCheck 90 31 bank node333 (88 :: 50 :: 86 :: sites word true) (54 :: 80 :: 60 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node331 : Certificate := .split 54 node332 node333

theorem node331_checked : bitCheck 90 31 bank node331 (88 :: 50 :: 86 :: sites word true) (80 :: 60 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node332_checked, node333_checked⟩

def node329 : Certificate := .split 80 node330 node331

theorem node329_checked : bitCheck 90 31 bank node329 (88 :: 50 :: 86 :: sites word true) (60 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node330_checked, node331_checked⟩

def node323 : Certificate := .split 60 node324 node329

theorem node323_checked : bitCheck 90 31 bank node323 (88 :: 50 :: 86 :: sites word true) (82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node324_checked, node329_checked⟩

def node335 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨77,3,4,3,7⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨39,5,4,3,9⟩, ⟨64,5,4,3,5⟩, ⟨37,6,4,3,3⟩, ⟨68,6,4,3,1⟩, ⟨36,7,4,3,12⟩, ⟨66,7,4,3,7⟩, ⟨42,8,4,3,1⟩, ⟨58,9,4,3,7⟩, ⟨40,10,4,3,5⟩, ⟨43,12,4,3,1⟩, ⟨44,12,4,3,5⟩, ⟨36,14,4,3,7⟩, ⟨44,14,4,3,4⟩, ⟨25,15,4,3,1⟩, ⟨35,15,4,3,12⟩, ⟨23,16,4,3,7⟩, ⟨1,17,4,3,11⟩, ⟨8,17,4,3,12⟩, ⟨18,17,4,3,1⟩, ⟨18,18,4,3,3⟩, ⟨18,19,4,3,7⟩, ⟨23,19,4,3,12⟩, ⟨18,21,4,3,7⟩, ⟨8,27,4,3,12⟩, ⟨68,1,20,12,1⟩, ⟨66,1,22,13,4⟩]

theorem node335_checked : bitCheck 90 31 bank node335 (80 :: 50 :: 86 :: sites word true) (88 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node337 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨76,1,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨64,5,4,3,1⟩, ⟨71,5,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨50,6,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨42,8,4,3,2⟩, ⟨40,10,4,3,2⟩, ⟨43,12,4,3,1⟩, ⟨50,12,4,3,1⟩, ⟨36,14,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,1⟩, ⟨23,21,4,3,2⟩, ⟨1,24,4,3,1⟩, ⟨67,2,12,8,1⟩]

theorem node337_checked : bitCheck 90 31 bank node337 (79 :: 50 :: 86 :: sites word true) (80 :: 88 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node338 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨67,1,4,3,1⟩, ⟨83,2,4,3,2⟩, ⟨67,3,4,3,1⟩, ⟨68,3,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨39,5,4,3,1⟩, ⟨36,7,4,3,3⟩, ⟨62,7,4,3,1⟩, ⟨42,8,4,3,3⟩, ⟨61,8,4,3,1⟩, ⟨39,11,4,3,1⟩, ⟨50,12,4,3,1⟩, ⟨36,14,4,3,3⟩, ⟨25,15,4,3,1⟩, ⟨39,16,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,2⟩, ⟨25,17,4,3,1⟩, ⟨18,18,4,3,2⟩, ⟨18,19,4,3,3⟩, ⟨18,21,4,3,3⟩, ⟨23,21,4,3,3⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,1⟩, ⟨37,6,7,5,1⟩]

theorem node338_checked : bitCheck 90 31 bank node338 (50 :: 86 :: sites word true) (79 :: 80 :: 88 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node336 : Certificate := .split 79 node337 node338

theorem node336_checked : bitCheck 90 31 bank node336 (50 :: 86 :: sites word true) (80 :: 88 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node337_checked, node338_checked⟩

def node334 : Certificate := .split 80 node335 node336

theorem node334_checked : bitCheck 90 31 bank node334 (50 :: 86 :: sites word true) (88 :: 82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node335_checked, node336_checked⟩

def node322 : Certificate := .split 88 node323 node334

theorem node322_checked : bitCheck 90 31 bank node322 (50 :: 86 :: sites word true) (82 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node323_checked, node334_checked⟩

def node306 : Certificate := .split 82 node307 node322

theorem node306_checked : bitCheck 90 31 bank node306 (50 :: 86 :: sites word true) (53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node307_checked, node322_checked⟩

def node340 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨75,1,4,3,2⟩, ⟨85,1,4,3,18⟩, ⟨55,3,4,3,8⟩, ⟨69,3,4,3,1⟩, ⟨80,3,4,3,14⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,24⟩, ⟨64,4,4,3,2⟩, ⟨68,5,4,3,7⟩, ⟨73,5,4,3,3⟩, ⟨37,6,4,3,24⟩, ⟨55,7,4,3,14⟩, ⟨55,9,4,3,14⟩, ⟨58,9,4,3,6⟩, ⟨60,9,4,3,6⟩, ⟨58,10,4,3,3⟩, ⟨44,11,4,3,22⟩, ⟨42,12,4,3,2⟩, ⟨43,12,4,3,18⟩, ⟨42,13,4,3,6⟩, ⟨43,13,4,3,3⟩, ⟨40,14,4,3,7⟩, ⟨44,14,4,3,7⟩, ⟨25,15,4,3,24⟩, ⟨23,16,4,3,24⟩, ⟨1,17,4,3,24⟩, ⟨8,17,4,3,24⟩, ⟨23,17,4,3,24⟩, ⟨18,18,4,3,15⟩, ⟨25,18,4,3,6⟩, ⟨18,19,4,3,21⟩, ⟨23,19,4,3,10⟩, ⟨18,21,4,3,18⟩, ⟨23,21,4,3,24⟩, ⟨8,27,4,3,10⟩]

theorem node340_checked : bitCheck 90 31 bank node340 (55 :: 86 :: sites word true) (50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node344 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨85,1,4,3,2⟩, ⟨86,1,4,3,1⟩, ⟨64,2,4,3,2⟩, ⟨64,3,4,3,2⟩, ⟨70,3,4,3,1⟩, ⟨70,3,7,5,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨73,5,4,3,1⟩, ⟨62,8,4,3,2⟩, ⟨61,9,4,3,1⟩, ⟨43,13,4,3,2⟩, ⟨44,13,4,3,2⟩, ⟨43,15,4,3,4⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,4⟩, ⟨23,17,4,3,2⟩, ⟨37,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,3⟩, ⟨18,21,4,3,4⟩, ⟨23,21,4,3,4⟩, ⟨1,24,4,3,4⟩, ⟨8,27,4,3,2⟩, ⟨66,1,12,8,1⟩, ⟨66,1,24,14,1⟩]

theorem node344_checked : bitCheck 90 31 bank node344 (73 :: 88 :: 70 :: 86 :: sites word true) (55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node346 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨67,1,4,3,2⟩, ⟨75,1,4,3,1⟩, ⟨76,1,4,3,1⟩, ⟨85,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨70,2,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨70,5,4,3,1⟩, ⟨58,6,4,3,2⟩, ⟨70,6,4,3,2⟩, ⟨61,9,4,3,1⟩, ⟨56,10,4,3,2⟩, ⟨25,12,4,3,1⟩, ⟨23,13,4,3,1⟩, ⟨44,13,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨37,17,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨8,27,4,3,1⟩]

theorem node346_checked : bitCheck 90 31 bank node346 (76 :: 88 :: 70 :: 86 :: sites word true) (73 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node347 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨67,1,4,3,1⟩, ⟨69,1,4,3,2⟩, ⟨86,1,4,3,4⟩, ⟨64,2,4,3,3⟩, ⟨61,3,4,3,1⟩, ⟨77,3,4,3,3⟩, ⟨79,3,4,3,3⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨39,5,4,3,2⟩, ⟨61,8,4,3,1⟩, ⟨62,8,4,3,3⟩, ⟨40,9,4,3,2⟩, ⟨61,9,4,3,1⟩, ⟨44,13,4,3,1⟩, ⟨44,14,4,3,2⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,4⟩, ⟨23,17,4,3,3⟩, ⟨37,17,4,3,2⟩, ⟨18,19,4,3,4⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,4⟩, ⟨23,21,4,3,4⟩, ⟨62,4,7,5,1⟩]

theorem node347_checked : bitCheck 90 31 bank node347 (88 :: 70 :: 86 :: sites word true) (76 :: 73 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node345 : Certificate := .split 76 node346 node347

theorem node345_checked : bitCheck 90 31 bank node345 (88 :: 70 :: 86 :: sites word true) (73 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node346_checked, node347_checked⟩

def node343 : Certificate := .split 73 node344 node345

theorem node343_checked : bitCheck 90 31 bank node343 (88 :: 70 :: 86 :: sites word true) (55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node344_checked, node345_checked⟩

def node349 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨68,1,4,3,1⟩, ⟨76,1,4,3,1⟩, ⟨67,3,4,3,2⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨39,5,4,3,3⟩, ⟨58,6,4,3,5⟩, ⟨64,6,4,3,1⟩, ⟨36,8,4,3,3⟩, ⟨58,9,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨56,10,4,3,4⟩, ⟨57,10,4,3,1⟩, ⟨25,12,4,3,3⟩, ⟨44,13,4,3,2⟩, ⟨40,14,4,3,1⟩, ⟨43,14,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,6⟩, ⟨23,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,6⟩, ⟨8,27,4,3,6⟩, ⟨68,1,20,12,2⟩, ⟨66,1,22,13,2⟩]

theorem node349_checked : bitCheck 90 31 bank node349 (76 :: 70 :: 86 :: sites word true) (88 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node350 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨68,1,4,3,3⟩, ⟨64,2,4,3,5⟩, ⟨83,2,4,3,3⟩, ⟨64,3,4,3,6⟩, ⟨77,3,4,3,6⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨58,4,4,3,3⟩, ⟨70,4,4,3,5⟩, ⟨39,5,4,3,9⟩, ⟨60,9,4,3,3⟩, ⟨44,10,4,3,1⟩, ⟨57,10,4,3,3⟩, ⟨42,12,4,3,1⟩, ⟨43,13,4,3,3⟩, ⟨40,14,4,3,1⟩, ⟨43,14,4,3,6⟩, ⟨44,14,4,3,9⟩, ⟨1,17,4,3,12⟩, ⟨8,17,4,3,12⟩, ⟨23,17,4,3,3⟩, ⟨25,18,4,3,9⟩, ⟨18,19,4,3,9⟩, ⟨23,19,4,3,3⟩, ⟨18,21,4,3,9⟩, ⟨23,21,4,3,12⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,9⟩, ⟨66,1,22,13,3⟩]

theorem node350_checked : bitCheck 90 31 bank node350 (70 :: 86 :: sites word true) (76 :: 88 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node348 : Certificate := .split 76 node349 node350

theorem node348_checked : bitCheck 90 31 bank node348 (70 :: 86 :: sites word true) (88 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node349_checked, node350_checked⟩

def node342 : Certificate := .split 88 node343 node348

theorem node342_checked : bitCheck 90 31 bank node342 (70 :: 86 :: sites word true) (55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node343_checked, node348_checked⟩

def node352 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨85,1,4,3,1⟩, ⟨58,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨61,5,4,3,2⟩, ⟨68,5,4,3,1⟩, ⟨72,5,4,3,1⟩, ⟨73,5,4,3,1⟩, ⟨61,8,4,3,1⟩, ⟨25,12,4,3,2⟩, ⟨40,14,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨8,27,4,3,2⟩]

theorem node352_checked : bitCheck 90 31 bank node352 (61 :: 86 :: sites word true) (70 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node355 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨66,1,4,3,1⟩, ⟨75,1,4,3,1⟩, ⟨76,1,4,3,1⟩, ⟨85,1,4,3,1⟩, ⟨86,1,4,3,1⟩, ⟨77,3,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨39,5,4,3,3⟩, ⟨64,5,4,3,1⟩, ⟨35,7,4,3,3⟩, ⟨68,7,4,3,1⟩, ⟨40,9,4,3,1⟩, ⟨49,11,4,3,1⟩, ⟨23,13,4,3,3⟩, ⟨43,14,4,3,1⟩, ⟨44,14,4,3,2⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨23,21,4,3,3⟩, ⟨1,24,4,3,2⟩, ⟨66,1,24,14,1⟩]

theorem node355_checked : bitCheck 90 31 bank node355 (49 :: 77 :: 86 :: sites word true) (61 :: 70 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node356 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨66,1,4,3,1⟩, ⟨76,1,4,3,4⟩, ⟨85,1,4,3,6⟩, ⟨60,2,4,3,1⟩, ⟨62,2,4,3,1⟩, ⟨77,3,4,3,10⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨64,7,4,3,4⟩, ⟨60,9,4,3,1⟩, ⟨44,10,4,3,1⟩, ⟨56,10,4,3,6⟩, ⟨57,10,4,3,3⟩, ⟨42,12,4,3,1⟩, ⟨43,13,4,3,2⟩, ⟨40,14,4,3,8⟩, ⟨44,14,4,3,8⟩, ⟨43,15,4,3,4⟩, ⟨1,17,4,3,12⟩, ⟨8,17,4,3,12⟩, ⟨23,17,4,3,9⟩, ⟨18,18,4,3,2⟩, ⟨18,19,4,3,4⟩, ⟨18,21,4,3,10⟩, ⟨23,21,4,3,10⟩, ⟨8,27,4,3,10⟩, ⟨67,2,7,5,6⟩, ⟨64,1,26,15,2⟩]

theorem node356_checked : bitCheck 90 31 bank node356 (77 :: 86 :: sites word true) (49 :: 61 :: 70 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node354 : Certificate := .split 49 node355 node356

theorem node354_checked : bitCheck 90 31 bank node354 (77 :: 86 :: sites word true) (61 :: 70 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node355_checked, node356_checked⟩

def node358 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨66,1,4,3,5⟩, ⟨79,1,4,3,1⟩, ⟨85,1,4,3,4⟩, ⟨58,2,4,3,1⟩, ⟨76,2,4,3,1⟩, ⟨73,3,4,3,3⟩, ⟨80,3,4,3,4⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨75,4,4,3,1⟩, ⟨39,5,4,3,3⟩, ⟨67,6,4,3,1⟩, ⟨57,7,4,3,5⟩, ⟨62,7,4,3,1⟩, ⟨56,10,4,3,1⟩, ⟨23,13,4,3,3⟩, ⟨40,14,4,3,1⟩, ⟨43,14,4,3,1⟩, ⟨44,14,4,3,3⟩, ⟨42,15,4,3,1⟩, ⟨43,15,4,3,2⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨23,17,4,3,6⟩, ⟨18,18,4,3,2⟩, ⟨18,19,4,3,5⟩, ⟨18,21,4,3,5⟩, ⟨23,21,4,3,6⟩, ⟨8,27,4,3,2⟩]

theorem node358_checked : bitCheck 90 31 bank node358 (57 :: 86 :: sites word true) (77 :: 61 :: 70 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node359 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨66,1,4,3,1⟩, ⟨85,1,4,3,3⟩, ⟨58,2,4,3,1⟩, ⟨73,3,4,3,2⟩, ⟨80,3,4,3,3⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨67,4,4,3,1⟩, ⟨68,5,4,3,1⟩, ⟨64,7,4,3,1⟩, ⟨40,9,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨44,10,4,3,3⟩, ⟨56,10,4,3,2⟩, ⟨42,12,4,3,1⟩, ⟨44,12,4,3,1⟩, ⟨23,13,4,3,4⟩, ⟨43,13,4,3,1⟩, ⟨40,14,4,3,1⟩, ⟨44,14,4,3,4⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨37,17,4,3,1⟩, ⟨18,19,4,3,2⟩, ⟨18,21,4,3,4⟩, ⟨23,21,4,3,6⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,1⟩, ⟨66,1,24,14,2⟩]

theorem node359_checked : bitCheck 90 31 bank node359 (86 :: sites word true) (57 :: 77 :: 61 :: 70 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node357 : Certificate := .split 57 node358 node359

theorem node357_checked : bitCheck 90 31 bank node357 (86 :: sites word true) (77 :: 61 :: 70 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node358_checked, node359_checked⟩

def node353 : Certificate := .split 77 node354 node357

theorem node353_checked : bitCheck 90 31 bank node353 (86 :: sites word true) (61 :: 70 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node354_checked, node357_checked⟩

def node351 : Certificate := .split 61 node352 node353

theorem node351_checked : bitCheck 90 31 bank node351 (86 :: sites word true) (70 :: 55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node352_checked, node353_checked⟩

def node341 : Certificate := .split 70 node342 node351

theorem node341_checked : bitCheck 90 31 bank node341 (86 :: sites word true) (55 :: 50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node342_checked, node351_checked⟩

def node339 : Certificate := .split 55 node340 node341

theorem node339_checked : bitCheck 90 31 bank node339 (86 :: sites word true) (50 :: 53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node340_checked, node341_checked⟩

def node305 : Certificate := .split 50 node306 node339

theorem node305_checked : bitCheck 90 31 bank node305 (86 :: sites word true) (53 :: 84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node306_checked, node339_checked⟩

def node293 : Certificate := .split 53 node294 node305

theorem node293_checked : bitCheck 90 31 bank node293 (86 :: sites word true) (84 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node294_checked, node305_checked⟩

def node257 : Certificate := .split 84 node258 node293

theorem node257_checked : bitCheck 90 31 bank node257 (86 :: sites word true) (63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node258_checked, node293_checked⟩

def node366 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨66,1,4,3,1⟩, ⟨82,1,4,3,1⟩, ⟨66,2,4,3,1⟩, ⟨65,3,4,3,1⟩, ⟨66,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨60,4,4,3,1⟩, ⟨68,4,4,3,1⟩, ⟨36,6,7,5,1⟩, ⟨60,6,4,3,1⟩, ⟨36,8,4,3,1⟩, ⟨42,8,4,3,1⟩, ⟨44,11,4,3,1⟩, ⟨42,15,4,3,1⟩, ⟨37,16,4,3,1⟩, ⟨40,16,4,3,1⟩, ⟨8,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node366_checked : bitCheck 90 31 bank node366 (60 :: 69 :: 85 :: 68 :: 72 :: 66 :: sites word true) (86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node367 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨66,1,4,3,2⟩, ⟨82,1,4,3,1⟩, ⟨66,2,4,3,2⟩, ⟨65,3,4,3,2⟩, ⟨66,3,4,3,2⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨64,4,4,3,2⟩, ⟨68,5,4,3,1⟩, ⟨37,6,4,3,4⟩, ⟨66,6,4,3,1⟩, ⟨42,8,4,3,6⟩, ⟨61,8,4,3,2⟩, ⟨25,12,4,3,1⟩, ⟨42,13,4,3,2⟩, ⟨42,15,4,3,6⟩, ⟨37,16,4,3,6⟩, ⟨40,16,4,3,6⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨18,18,4,3,6⟩, ⟨25,18,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,6⟩, ⟨64,1,22,13,4⟩]

theorem node367_checked : bitCheck 90 31 bank node367 (69 :: 85 :: 68 :: 72 :: 66 :: sites word true) (60 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node365 : Certificate := .split 60 node366 node367

theorem node365_checked : bitCheck 90 31 bank node365 (69 :: 85 :: 68 :: 72 :: 66 :: sites word true) (86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node366_checked, node367_checked⟩

def node369 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨65,1,4,3,1⟩, ⟨66,2,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨64,4,4,3,1⟩, ⟨56,5,4,3,1⟩, ⟨66,6,4,3,1⟩, ⟨61,7,4,3,1⟩, ⟨35,9,4,3,1⟩, ⟨39,11,4,3,1⟩, ⟨44,11,4,3,1⟩, ⟨25,12,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,1⟩, ⟨23,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,1⟩]

theorem node369_checked : bitCheck 90 31 bank node369 (61 :: 85 :: 68 :: 72 :: 66 :: sites word true) (69 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node371 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨65,1,4,3,3⟩, ⟨82,1,4,3,1⟩, ⟨66,2,4,3,3⟩, ⟨79,2,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨68,4,4,3,4⟩, ⟨70,5,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨60,6,4,3,1⟩, ⟨62,6,4,3,2⟩, ⟨66,6,4,3,3⟩, ⟨66,7,4,3,3⟩, ⟨68,7,4,3,3⟩, ⟨42,8,4,3,4⟩, ⟨64,8,4,3,4⟩, ⟨44,11,4,3,3⟩, ⟨44,12,4,3,4⟩, ⟨23,13,4,3,2⟩, ⟨40,13,4,3,3⟩, ⟨25,14,4,3,1⟩, ⟨43,14,4,3,3⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,4⟩, ⟨23,17,4,3,1⟩, ⟨18,18,4,3,4⟩, ⟨18,21,4,3,3⟩, ⟨1,24,4,3,1⟩, ⟨65,3,7,5,1⟩]

theorem node371_checked : bitCheck 90 31 bank node371 (80 :: 85 :: 68 :: 72 :: 66 :: sites word true) (61 :: 69 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node372 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨65,1,4,3,3⟩, ⟨66,2,4,3,3⟩, ⟨83,2,4,3,3⟩, ⟨68,3,4,3,1⟩, ⟨79,3,4,3,3⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨64,4,4,3,3⟩, ⟨66,6,4,3,3⟩, ⟨42,8,4,3,3⟩, ⟨35,9,4,3,3⟩, ⟨44,11,4,3,2⟩, ⟨43,14,4,3,1⟩, ⟨23,16,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,2⟩, ⟨18,18,4,3,3⟩, ⟨18,19,4,3,3⟩, ⟨18,21,4,3,3⟩, ⟨1,24,4,3,3⟩]

theorem node372_checked : bitCheck 90 31 bank node372 (85 :: 68 :: 72 :: 66 :: sites word true) (80 :: 61 :: 69 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node370 : Certificate := .split 80 node371 node372

theorem node370_checked : bitCheck 90 31 bank node370 (85 :: 68 :: 72 :: 66 :: sites word true) (61 :: 69 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node371_checked, node372_checked⟩

def node368 : Certificate := .split 61 node369 node370

theorem node368_checked : bitCheck 90 31 bank node368 (85 :: 68 :: 72 :: 66 :: sites word true) (69 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node369_checked, node370_checked⟩

def node364 : Certificate := .split 69 node365 node368

theorem node364_checked : bitCheck 90 31 bank node364 (85 :: 68 :: 72 :: 66 :: sites word true) (86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node365_checked, node368_checked⟩

def node374 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨65,1,4,3,2⟩, ⟨72,1,4,3,2⟩, ⟨66,2,4,3,2⟩, ⟨66,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨64,4,4,3,1⟩, ⟨68,4,4,3,1⟩, ⟨71,4,4,3,2⟩, ⟨66,6,4,3,2⟩, ⟨68,7,4,3,2⟩, ⟨42,8,4,3,2⟩, ⟨64,8,4,3,1⟩, ⟨35,9,4,3,2⟩, ⟨44,11,4,3,1⟩, ⟨55,11,4,3,1⟩, ⟨25,12,4,3,2⟩, ⟨42,15,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨18,21,4,3,2⟩]

theorem node374_checked : bitCheck 90 31 bank node374 (75 :: 68 :: 72 :: 66 :: sites word true) (85 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node376 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨66,1,4,3,1⟩, ⟨71,1,4,3,1⟩, ⟨66,2,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨64,4,4,3,1⟩, ⟨72,5,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨66,6,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨42,8,4,3,1⟩, ⟨50,11,4,3,1⟩, ⟨40,13,4,3,1⟩, ⟨35,15,4,3,1⟩, ⟨40,16,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node376_checked : bitCheck 90 31 bank node376 (50 :: 68 :: 72 :: 66 :: sites word true) (75 :: 85 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node377 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨65,1,4,3,1⟩, ⟨66,1,4,3,2⟩, ⟨66,2,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨64,4,4,3,2⟩, ⟨65,6,4,3,1⟩, ⟨66,6,4,3,2⟩, ⟨58,8,4,3,2⟩, ⟨44,11,4,3,1⟩, ⟨40,13,4,3,2⟩, ⟨42,15,4,3,2⟩, ⟨23,16,4,3,1⟩, ⟨40,16,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,2⟩]

theorem node377_checked : bitCheck 90 31 bank node377 (68 :: 72 :: 66 :: sites word true) (50 :: 75 :: 85 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node375 : Certificate := .split 50 node376 node377

theorem node375_checked : bitCheck 90 31 bank node375 (68 :: 72 :: 66 :: sites word true) (75 :: 85 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node376_checked, node377_checked⟩

def node373 : Certificate := .split 75 node374 node375

theorem node373_checked : bitCheck 90 31 bank node373 (68 :: 72 :: 66 :: sites word true) (85 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node374_checked, node375_checked⟩

def node363 : Certificate := .split 85 node364 node373

theorem node363_checked : bitCheck 90 31 bank node363 (68 :: 72 :: 66 :: sites word true) (86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node364_checked, node373_checked⟩

def node380 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨76,2,4,3,2⟩, ⟨72,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨57,4,4,3,1⟩, ⟨60,6,4,3,2⟩, ⟨66,6,4,3,2⟩, ⟨36,7,4,3,1⟩, ⟨36,7,7,5,2⟩, ⟨58,7,4,3,1⟩, ⟨44,11,4,3,2⟩, ⟨42,12,4,3,2⟩, ⟨44,13,4,3,2⟩, ⟨25,14,4,3,1⟩, ⟨42,15,4,3,2⟩, ⟨37,16,4,3,1⟩, ⟨40,16,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,2⟩]

theorem node380_checked : bitCheck 90 31 bank node380 (78 :: 57 :: 72 :: 66 :: sites word true) (68 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node381 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨64,1,4,3,1⟩, ⟨66,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨72,4,4,3,1⟩, ⟨64,6,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨58,7,4,3,1⟩, ⟨57,9,4,3,1⟩, ⟨44,11,4,3,2⟩, ⟨25,12,4,3,1⟩, ⟨40,13,4,3,1⟩, ⟨43,13,4,3,1⟩, ⟨44,13,4,3,2⟩, ⟨25,14,4,3,1⟩, ⟨43,14,4,3,2⟩, ⟨42,15,4,3,2⟩, ⟨43,15,4,3,1⟩, ⟨40,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,2⟩]

theorem node381_checked : bitCheck 90 31 bank node381 (57 :: 72 :: 66 :: sites word true) (78 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node379 : Certificate := .split 78 node380 node381

theorem node379_checked : bitCheck 90 31 bank node379 (57 :: 72 :: 66 :: sites word true) (68 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node380_checked, node381_checked⟩

def node384 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨64,1,4,3,6⟩, ⟨71,1,4,3,2⟩, ⟨70,2,4,3,4⟩, ⟨83,2,4,3,5⟩, ⟨66,3,4,3,6⟩, ⟨35,4,4,3,6⟩, ⟨72,4,4,3,2⟩, ⟨67,5,4,3,6⟩, ⟨36,6,7,5,6⟩, ⟨60,6,4,3,6⟩, ⟨67,6,4,3,1⟩, ⟨66,7,4,3,1⟩, ⟨36,8,4,3,6⟩, ⟨42,8,4,3,4⟩, ⟨40,9,4,3,2⟩, ⟨40,10,4,3,2⟩, ⟨43,12,4,3,2⟩, ⟨23,13,4,3,2⟩, ⟨25,14,4,3,6⟩, ⟨23,16,4,3,4⟩, ⟨40,16,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨25,18,4,3,3⟩, ⟨23,19,4,3,3⟩, ⟨18,21,4,3,6⟩, ⟨18,22,4,3,4⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,1⟩]

theorem node384_checked : bitCheck 90 31 bank node384 (67 :: 60 :: 72 :: 66 :: sites word true) (57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node386 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨69,1,4,3,1⟩, ⟨60,2,4,3,1⟩, ⟨70,2,4,3,2⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨58,4,4,3,1⟩, ⟨60,5,4,3,2⟩, ⟨72,5,4,3,1⟩, ⟨36,6,7,5,2⟩, ⟨60,6,4,3,2⟩, ⟨71,6,4,3,1⟩, ⟨36,8,4,3,2⟩, ⟨64,8,4,3,1⟩, ⟨40,10,4,3,2⟩, ⟨40,13,4,3,1⟩, ⟨42,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨37,16,4,3,1⟩, ⟨8,17,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,2⟩]

theorem node386_checked : bitCheck 90 31 bank node386 (70 :: 60 :: 72 :: 66 :: sites word true) (67 :: 57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node387 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨71,1,4,3,3⟩, ⟨82,1,4,3,1⟩, ⟨60,2,4,3,8⟩, ⟨83,2,4,3,6⟩, ⟨66,3,4,3,8⟩, ⟨76,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨72,4,4,3,7⟩, ⟨72,5,4,3,2⟩, ⟨36,6,7,5,8⟩, ⟨60,6,4,3,8⟩, ⟨65,6,4,3,1⟩, ⟨58,7,4,3,1⟩, ⟨36,8,4,3,8⟩, ⟨42,8,4,3,2⟩, ⟨58,8,4,3,5⟩, ⟨39,11,4,3,5⟩, ⟨44,11,4,3,4⟩, ⟨25,12,4,3,3⟩, ⟨53,12,4,3,2⟩, ⟨40,13,4,3,6⟩, ⟨35,15,4,3,1⟩, ⟨23,16,4,3,4⟩, ⟨40,16,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨18,21,4,3,8⟩, ⟨1,24,4,3,5⟩]

theorem node387_checked : bitCheck 90 31 bank node387 (60 :: 72 :: 66 :: sites word true) (70 :: 67 :: 57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node385 : Certificate := .split 70 node386 node387

theorem node385_checked : bitCheck 90 31 bank node385 (60 :: 72 :: 66 :: sites word true) (67 :: 57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node386_checked, node387_checked⟩

def node383 : Certificate := .split 67 node384 node385

theorem node383_checked : bitCheck 90 31 bank node383 (60 :: 72 :: 66 :: sites word true) (57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node384_checked, node385_checked⟩

def node389 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨81,2,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨72,5,4,3,1⟩, ⟨66,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨42,8,4,3,3⟩, ⟨35,9,4,3,2⟩, ⟨44,11,4,3,3⟩, ⟨25,12,4,3,2⟩, ⟨40,13,4,3,1⟩, ⟨40,16,4,3,2⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨18,18,4,3,3⟩, ⟨23,19,4,3,1⟩, ⟨8,27,4,3,1⟩, ⟨64,1,14,9,1⟩, ⟨64,1,22,13,1⟩, ⟨64,1,26,15,1⟩]

theorem node389_checked : bitCheck 90 31 bank node389 (77 :: 72 :: 66 :: sites word true) (60 :: 57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node391 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨70,2,4,3,1⟩, ⟨81,2,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨66,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨42,8,4,3,1⟩, ⟨56,8,4,3,1⟩, ⟨43,13,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨23,16,4,3,1⟩, ⟨40,16,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node391_checked : bitCheck 90 31 bank node391 (56 :: 72 :: 66 :: sites word true) (77 :: 60 :: 57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node392 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨64,1,4,3,2⟩, ⟨70,2,4,3,1⟩, ⟨81,2,4,3,2⟩, ⟨66,3,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨37,6,4,3,2⟩, ⟨66,6,4,3,2⟩, ⟨70,6,4,3,1⟩, ⟨42,8,4,3,2⟩, ⟨58,8,4,3,1⟩, ⟨35,9,4,3,2⟩, ⟨39,11,4,3,2⟩, ⟨25,12,4,3,1⟩, ⟨40,13,4,3,2⟩, ⟨43,15,4,3,1⟩, ⟨23,16,4,3,2⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,4⟩, ⟨18,18,4,3,4⟩, ⟨23,19,4,3,2⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,2⟩, ⟨64,1,26,15,2⟩]

theorem node392_checked : bitCheck 90 31 bank node392 (72 :: 66 :: sites word true) (56 :: 77 :: 60 :: 57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node390 : Certificate := .split 56 node391 node392

theorem node390_checked : bitCheck 90 31 bank node390 (72 :: 66 :: sites word true) (77 :: 60 :: 57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node391_checked, node392_checked⟩

def node388 : Certificate := .split 77 node389 node390

theorem node388_checked : bitCheck 90 31 bank node388 (72 :: 66 :: sites word true) (60 :: 57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node389_checked, node390_checked⟩

def node382 : Certificate := .split 60 node383 node388

theorem node382_checked : bitCheck 90 31 bank node382 (72 :: 66 :: sites word true) (57 :: 68 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node383_checked, node388_checked⟩

def node378 : Certificate := .split 57 node379 node382

theorem node378_checked : bitCheck 90 31 bank node378 (72 :: 66 :: sites word true) (68 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node379_checked, node382_checked⟩

def node362 : Certificate := .split 68 node363 node378

theorem node362_checked : bitCheck 90 31 bank node362 (72 :: 66 :: sites word true) (86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node363_checked, node378_checked⟩

def node395 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨83,2,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨39,5,4,3,3⟩, ⟨67,6,4,3,1⟩, ⟨71,6,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨66,7,4,3,1⟩, ⟨42,8,4,3,2⟩, ⟨57,9,4,3,2⟩, ⟨44,10,4,3,3⟩, ⟨43,11,4,3,3⟩, ⟨44,11,4,3,2⟩, ⟨42,12,4,3,3⟩, ⟨40,13,4,3,1⟩, ⟨25,14,4,3,2⟩, ⟨40,14,4,3,3⟩, ⟨42,14,4,3,2⟩, ⟨25,15,4,3,1⟩, ⟨39,15,4,3,3⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨37,17,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,3⟩, ⟨18,22,4,3,3⟩]

theorem node395_checked : bitCheck 90 31 bank node395 (84 :: 54 :: 66 :: sites word true) (72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node396 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨66,1,4,3,4⟩, ⟨83,2,4,3,3⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨54,4,4,3,4⟩, ⟨39,5,4,3,16⟩, ⟨60,5,4,3,1⟩, ⟨67,6,4,3,2⟩, ⟨36,7,4,3,4⟩, ⟨66,7,4,3,12⟩, ⟨42,8,4,3,12⟩, ⟨61,8,4,3,1⟩, ⟨44,10,4,3,16⟩, ⟨43,11,4,3,15⟩, ⟨44,11,4,3,14⟩, ⟨42,12,4,3,16⟩, ⟨43,13,4,3,2⟩, ⟨44,13,4,3,12⟩, ⟨25,14,4,3,8⟩, ⟨40,14,4,3,12⟩, ⟨25,15,4,3,2⟩, ⟨37,16,4,3,8⟩, ⟨1,17,4,3,16⟩, ⟨8,17,4,3,16⟩, ⟨37,17,4,3,15⟩, ⟨25,18,4,3,11⟩, ⟨18,19,4,3,14⟩, ⟨23,19,4,3,4⟩, ⟨18,21,4,3,15⟩, ⟨8,27,4,3,12⟩, ⟨67,3,7,5,1⟩, ⟨67,2,12,8,1⟩]

theorem node396_checked : bitCheck 90 31 bank node396 (54 :: 66 :: sites word true) (84 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node394 : Certificate := .split 84 node395 node396

theorem node394_checked : bitCheck 90 31 bank node394 (54 :: 66 :: sites word true) (72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node395_checked, node396_checked⟩

def node400 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨65,1,4,3,3⟩, ⟨82,1,4,3,2⟩, ⟨83,2,4,3,4⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨76,4,4,3,4⟩, ⟨37,6,4,3,6⟩, ⟨42,8,4,3,4⟩, ⟨36,8,7,5,2⟩, ⟨55,9,4,3,4⟩, ⟨25,10,7,5,3⟩, ⟨44,11,4,3,6⟩, ⟨56,11,4,3,2⟩, ⟨43,12,4,3,1⟩, ⟨44,12,4,3,1⟩, ⟨36,14,4,3,2⟩, ⟨25,15,4,3,6⟩, ⟨43,15,4,3,2⟩, ⟨23,16,4,3,6⟩, ⟨37,16,4,3,6⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,6⟩, ⟨23,17,4,3,6⟩, ⟨25,18,4,3,5⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,4⟩, ⟨18,22,4,3,6⟩]

theorem node400_checked : bitCheck 90 31 bank node400 (55 :: 85 :: 84 :: 66 :: sites word true) (54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node404 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨82,1,4,3,1⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨76,4,4,3,1⟩, ⟨61,5,4,3,1⟩, ⟨42,8,4,3,1⟩, ⟨36,8,7,5,1⟩, ⟨35,9,4,3,1⟩, ⟨42,11,4,3,1⟩, ⟨53,12,4,3,1⟩, ⟨40,13,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨42,14,4,3,1⟩, ⟨37,16,4,3,1⟩, ⟨8,17,4,3,1⟩, ⟨23,17,4,3,1⟩, ⟨1,24,4,3,1⟩]

theorem node404_checked : bitCheck 90 31 bank node404 (53 :: 78 :: 76 :: 85 :: 84 :: 66 :: sites word true) (55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node405 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨75,1,4,3,2⟩, ⟨76,1,4,3,2⟩, ⟨82,1,4,3,5⟩, ⟨83,2,4,3,4⟩, ⟨76,3,4,3,4⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨76,4,4,3,9⟩, ⟨61,5,4,3,9⟩, ⟨35,7,4,3,7⟩, ⟨42,8,4,3,7⟩, ⟨36,8,7,5,9⟩, ⟨57,9,4,3,7⟩, ⟨58,9,4,3,9⟩, ⟨60,9,4,3,4⟩, ⟨25,12,4,3,5⟩, ⟨39,13,4,3,4⟩, ⟨36,14,4,3,9⟩, ⟨42,14,4,3,9⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,16⟩, ⟨23,17,4,3,9⟩, ⟨25,18,4,3,2⟩, ⟨18,21,4,3,3⟩, ⟨18,22,4,3,16⟩, ⟨1,24,4,3,4⟩, ⟨65,4,7,5,5⟩, ⟨64,1,26,15,7⟩]

theorem node405_checked : bitCheck 90 31 bank node405 (78 :: 76 :: 85 :: 84 :: 66 :: sites word true) (53 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node403 : Certificate := .split 53 node404 node405

theorem node403_checked : bitCheck 90 31 bank node403 (78 :: 76 :: 85 :: 84 :: 66 :: sites word true) (55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node404_checked, node405_checked⟩

def node407 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨64,1,4,3,1⟩, ⟨74,1,4,3,2⟩, ⟨82,1,4,3,1⟩, ⟨83,2,4,3,2⟩, ⟨76,3,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨76,4,4,3,3⟩, ⟨77,4,4,3,1⟩, ⟨66,5,4,3,1⟩, ⟨35,7,4,3,3⟩, ⟨42,8,4,3,3⟩, ⟨36,8,7,5,2⟩, ⟨57,9,4,3,1⟩, ⟨25,12,4,3,3⟩, ⟨23,13,4,3,3⟩, ⟨40,13,4,3,1⟩, ⟨43,14,4,3,2⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,1⟩, ⟨36,17,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨1,24,4,3,3⟩, ⟨64,1,7,5,2⟩]

theorem node407_checked : bitCheck 90 31 bank node407 (49 :: 76 :: 85 :: 84 :: 66 :: sites word true) (78 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node408 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨64,1,4,3,9⟩, ⟨73,1,4,3,2⟩, ⟨74,1,4,3,1⟩, ⟨82,1,4,3,1⟩, ⟨83,2,4,3,8⟩, ⟨76,3,4,3,8⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨73,4,4,3,7⟩, ⟨76,4,4,3,9⟩, ⟨77,4,4,3,1⟩, ⟨61,5,4,3,9⟩, ⟨42,8,4,3,10⟩, ⟨36,8,7,5,9⟩, ⟨57,9,4,3,4⟩, ⟨42,14,4,3,8⟩, ⟨37,16,4,3,9⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,10⟩, ⟨23,17,4,3,6⟩, ⟨36,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,2⟩, ⟨18,21,4,3,1⟩, ⟨18,22,4,3,10⟩, ⟨64,1,26,15,1⟩]

theorem node408_checked : bitCheck 90 31 bank node408 (76 :: 85 :: 84 :: 66 :: sites word true) (49 :: 78 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node406 : Certificate := .split 49 node407 node408

theorem node406_checked : bitCheck 90 31 bank node406 (76 :: 85 :: 84 :: 66 :: sites word true) (78 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node407_checked, node408_checked⟩

def node402 : Certificate := .split 78 node403 node406

theorem node402_checked : bitCheck 90 31 bank node402 (76 :: 85 :: 84 :: 66 :: sites word true) (55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node403_checked, node406_checked⟩

def node410 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨82,1,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨74,5,4,3,2⟩, ⟨35,7,4,3,3⟩, ⟨36,7,4,3,1⟩, ⟨42,8,4,3,3⟩, ⟨61,8,4,3,2⟩, ⟨57,9,4,3,1⟩, ⟨60,9,4,3,2⟩, ⟨43,14,4,3,2⟩, ⟨43,15,4,3,1⟩, ⟨37,16,4,3,4⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,4⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,4⟩, ⟨1,24,4,3,1⟩, ⟨64,1,7,5,2⟩, ⟨64,1,26,15,2⟩]

theorem node410_checked : bitCheck 90 31 bank node410 (69 :: 85 :: 84 :: 66 :: sites word true) (76 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node412 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨64,1,4,3,1⟩, ⟨65,1,4,3,1⟩, ⟨82,1,4,3,2⟩, ⟨64,2,4,3,1⟩, ⟨83,2,4,3,2⟩, ⟨74,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨73,5,4,3,2⟩, ⟨42,8,4,3,2⟩, ⟨25,12,4,3,2⟩, ⟨40,13,4,3,2⟩, ⟨42,14,4,3,1⟩, ⟨43,14,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,19,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,2⟩]

theorem node412_checked : bitCheck 90 31 bank node412 (83 :: 85 :: 84 :: 66 :: sites word true) (69 :: 76 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node414 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨64,1,4,3,2⟩, ⟨65,1,4,3,3⟩, ⟨71,2,4,3,2⟩, ⟨78,2,4,3,2⟩, ⟨79,3,4,3,8⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨36,7,4,3,8⟩, ⟨64,7,4,3,6⟩, ⟨66,7,4,3,6⟩, ⟨68,7,4,3,5⟩, ⟨58,8,4,3,8⟩, ⟨25,12,4,3,8⟩, ⟨53,12,4,3,3⟩, ⟨25,14,4,3,3⟩, ⟨42,14,4,3,6⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨36,17,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨18,21,4,3,8⟩, ⟨18,22,4,3,8⟩]

theorem node414_checked : bitCheck 90 31 bank node414 (82 :: 85 :: 84 :: 66 :: sites word true) (83 :: 69 :: 76 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node415 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨65,1,4,3,2⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨74,5,4,3,2⟩, ⟨35,7,4,3,1⟩, ⟨64,7,4,3,3⟩, ⟨66,7,4,3,1⟩, ⟨42,8,4,3,3⟩, ⟨57,9,4,3,2⟩, ⟨53,12,4,3,1⟩, ⟨42,14,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,1⟩, ⟨36,17,4,3,2⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,3⟩, ⟨18,22,4,3,3⟩, ⟨1,24,4,3,2⟩]

theorem node415_checked : bitCheck 90 31 bank node415 (85 :: 84 :: 66 :: sites word true) (82 :: 83 :: 69 :: 76 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node413 : Certificate := .split 82 node414 node415

theorem node413_checked : bitCheck 90 31 bank node413 (85 :: 84 :: 66 :: sites word true) (83 :: 69 :: 76 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node414_checked, node415_checked⟩

def node411 : Certificate := .split 83 node412 node413

theorem node411_checked : bitCheck 90 31 bank node411 (85 :: 84 :: 66 :: sites word true) (69 :: 76 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node412_checked, node413_checked⟩

def node409 : Certificate := .split 69 node410 node411

theorem node409_checked : bitCheck 90 31 bank node409 (85 :: 84 :: 66 :: sites word true) (76 :: 55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node410_checked, node411_checked⟩

def node401 : Certificate := .split 76 node402 node409

theorem node401_checked : bitCheck 90 31 bank node401 (85 :: 84 :: 66 :: sites word true) (55 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node402_checked, node409_checked⟩

def node399 : Certificate := .split 55 node400 node401

theorem node399_checked : bitCheck 90 31 bank node399 (85 :: 84 :: 66 :: sites word true) (54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node400_checked, node401_checked⟩

def node417 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨64,1,4,3,7⟩, ⟨81,1,4,3,5⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨61,4,4,3,3⟩, ⟨76,4,4,3,6⟩, ⟨73,5,4,3,4⟩, ⟨37,6,4,3,10⟩, ⟨68,7,4,3,1⟩, ⟨42,8,4,3,10⟩, ⟨36,8,7,5,4⟩, ⟨55,9,4,3,3⟩, ⟨60,9,4,3,6⟩, ⟨44,11,4,3,10⟩, ⟨40,13,4,3,7⟩, ⟨42,13,4,3,5⟩, ⟨43,13,4,3,1⟩, ⟨25,14,4,3,3⟩, ⟨25,15,4,3,10⟩, ⟨23,16,4,3,6⟩, ⟨39,16,4,3,4⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,10⟩, ⟨23,17,4,3,10⟩, ⟨25,18,4,3,3⟩, ⟨18,19,4,3,9⟩, ⟨23,19,4,3,4⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,9⟩]

theorem node417_checked : bitCheck 90 31 bank node417 (55 :: 84 :: 66 :: sites word true) (85 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node419 : Certificate := .dual 120 [⟨35,1,12,8,120⟩, ⟨74,1,4,3,2⟩, ⟨68,3,4,3,13⟩, ⟨35,4,4,3,120⟩, ⟨36,4,4,3,120⟩, ⟨76,4,4,3,9⟩, ⟨61,5,4,3,2⟩, ⟨71,6,4,3,15⟩, ⟨36,7,4,3,120⟩, ⟨66,7,4,3,37⟩, ⟨42,8,4,3,120⟩, ⟨36,8,7,5,33⟩, ⟨56,9,4,3,31⟩, ⟨40,10,4,3,41⟩, ⟨25,12,4,3,111⟩, ⟨53,12,4,3,15⟩, ⟨40,13,4,3,39⟩, ⟨43,13,4,3,46⟩, ⟨25,14,4,3,46⟩, ⟨36,14,4,3,46⟩, ⟨1,17,4,3,87⟩, ⟨8,17,4,3,120⟩, ⟨36,17,4,3,4⟩, ⟨25,18,4,3,7⟩, ⟨35,18,4,3,15⟩, ⟨18,19,4,3,44⟩, ⟨18,21,4,3,46⟩, ⟨18,22,4,3,120⟩, ⟨1,24,4,3,9⟩, ⟨64,1,26,15,74⟩]

theorem node419_checked : bitCheck 90 31 bank node419 (50 :: 84 :: 66 :: sites word true) (55 :: 85 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node421 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨64,1,4,3,4⟩, ⟨81,1,4,3,5⟩, ⟨64,2,4,3,3⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨61,5,4,3,5⟩, ⟨71,6,4,3,2⟩, ⟨61,7,4,3,2⟩, ⟨36,8,7,5,2⟩, ⟨53,8,4,3,2⟩, ⟨58,8,4,3,1⟩, ⟨57,9,4,3,2⟩, ⟨60,9,4,3,5⟩, ⟨25,12,4,3,8⟩, ⟨53,12,4,3,3⟩, ⟨25,14,4,3,3⟩, ⟨42,14,4,3,4⟩, ⟨43,15,4,3,7⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,8⟩, ⟨23,17,4,3,6⟩, ⟨25,18,4,3,7⟩, ⟨18,19,4,3,4⟩, ⟨23,19,4,3,7⟩, ⟨18,22,4,3,6⟩, ⟨8,27,4,3,2⟩, ⟨64,1,26,15,1⟩]

theorem node421_checked : bitCheck 90 31 bank node421 (61 :: 84 :: 66 :: sites word true) (50 :: 55 :: 85 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node422 : Certificate := .dual 240 [⟨35,1,12,8,240⟩, ⟨64,1,4,3,42⟩, ⟨81,1,4,3,14⟩, ⟨78,2,4,3,71⟩, ⟨78,3,4,3,14⟩, ⟨35,4,4,3,169⟩, ⟨36,4,4,3,240⟩, ⟨76,4,4,3,42⟩, ⟨58,6,4,3,28⟩, ⟨65,6,4,3,14⟩, ⟨71,6,4,3,113⟩, ⟨35,7,4,3,226⟩, ⟨66,7,4,3,28⟩, ⟨36,8,7,5,71⟩, ⟨58,8,4,3,42⟩, ⟨57,9,4,3,141⟩, ⟨60,9,4,3,56⟩, ⟨25,11,4,3,71⟩, ⟨53,12,4,3,14⟩, ⟨40,13,4,3,141⟩, ⟨43,13,4,3,14⟩, ⟨25,14,4,3,28⟩, ⟨43,15,4,3,99⟩, ⟨1,17,4,3,169⟩, ⟨8,17,4,3,240⟩, ⟨23,17,4,3,99⟩, ⟨36,17,4,3,42⟩, ⟨35,18,4,3,14⟩, ⟨18,21,4,3,113⟩, ⟨18,22,4,3,240⟩, ⟨1,24,4,3,14⟩, ⟨64,1,7,5,71⟩, ⟨64,1,26,15,99⟩]

theorem node422_checked : bitCheck 90 31 bank node422 (84 :: 66 :: sites word true) (61 :: 50 :: 55 :: 85 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node420 : Certificate := .split 61 node421 node422

theorem node420_checked : bitCheck 90 31 bank node420 (84 :: 66 :: sites word true) (50 :: 55 :: 85 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node421_checked, node422_checked⟩

def node418 : Certificate := .split 50 node419 node420

theorem node418_checked : bitCheck 90 31 bank node418 (84 :: 66 :: sites word true) (55 :: 85 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node419_checked, node420_checked⟩

def node416 : Certificate := .split 55 node417 node418

theorem node416_checked : bitCheck 90 31 bank node416 (84 :: 66 :: sites word true) (85 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node417_checked, node418_checked⟩

def node398 : Certificate := .split 85 node399 node416

theorem node398_checked : bitCheck 90 31 bank node398 (84 :: 66 :: sites word true) (54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node399_checked, node416_checked⟩

def node425 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨64,1,4,3,1⟩, ⟨65,1,4,3,1⟩, ⟨66,1,4,3,1⟩, ⟨67,2,4,3,1⟩, ⟨64,3,4,3,1⟩, ⟨67,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨61,5,4,3,1⟩, ⟨73,5,4,3,2⟩, ⟨67,6,4,3,2⟩, ⟨36,7,4,3,2⟩, ⟨66,7,4,3,2⟩, ⟨58,8,4,3,2⟩, ⟨44,11,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,2⟩, ⟨8,27,4,3,2⟩]

theorem node425_checked : bitCheck 90 31 bank node425 (67 :: 73 :: 66 :: sites word true) (84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node427 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨73,1,4,3,1⟩, ⟨64,2,4,3,8⟩, ⟨65,3,4,3,7⟩, ⟨73,3,4,3,4⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨56,4,4,3,2⟩, ⟨61,4,4,3,1⟩, ⟨61,5,4,3,3⟩, ⟨68,5,4,3,10⟩, ⟨36,7,4,3,8⟩, ⟨61,7,4,3,2⟩, ⟨66,7,4,3,10⟩, ⟨42,8,4,3,2⟩, ⟨65,8,4,3,2⟩, ⟨35,9,4,3,2⟩, ⟨44,11,4,3,10⟩, ⟨43,13,4,3,1⟩, ⟨43,15,4,3,8⟩, ⟨37,16,4,3,8⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨23,17,4,3,2⟩, ⟨25,18,4,3,4⟩, ⟨18,19,4,3,7⟩, ⟨18,21,4,3,8⟩, ⟨1,24,4,3,10⟩, ⟨8,27,4,3,8⟩, ⟨70,3,7,5,2⟩]

theorem node427_checked : bitCheck 90 31 bank node427 (68 :: 73 :: 66 :: sites word true) (67 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node428 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨65,4,4,3,3⟩, ⟨61,5,4,3,1⟩, ⟨73,5,4,3,2⟩, ⟨64,6,4,3,1⟩, ⟨64,7,4,3,1⟩, ⟨66,7,4,3,2⟩, ⟨42,8,4,3,3⟩, ⟨35,9,4,3,1⟩, ⟨55,9,4,3,1⟩, ⟨40,13,4,3,2⟩, ⟨25,15,4,3,1⟩, ⟨23,16,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,3⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,2⟩, ⟨70,3,7,5,1⟩]

theorem node428_checked : bitCheck 90 31 bank node428 (73 :: 66 :: sites word true) (68 :: 67 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node426 : Certificate := .split 68 node427 node428

theorem node426_checked : bitCheck 90 31 bank node426 (73 :: 66 :: sites word true) (67 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node427_checked, node428_checked⟩

def node424 : Certificate := .split 67 node425 node426

theorem node424_checked : bitCheck 90 31 bank node424 (73 :: 66 :: sites word true) (84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node425_checked, node426_checked⟩

def node432 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨76,1,4,3,1⟩, ⟨77,1,4,3,4⟩, ⟨79,1,4,3,1⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨57,4,4,3,1⟩, ⟨75,4,4,3,5⟩, ⟨37,6,4,3,6⟩, ⟨58,6,4,3,2⟩, ⟨35,7,4,3,6⟩, ⟨36,7,4,3,5⟩, ⟨68,7,4,3,1⟩, ⟨49,9,4,3,2⟩, ⟨39,10,4,3,1⟩, ⟨58,10,4,3,1⟩, ⟨49,11,4,3,2⟩, ⟨25,12,4,3,5⟩, ⟨23,13,4,3,2⟩, ⟨40,13,4,3,6⟩, ⟨43,14,4,3,4⟩, ⟨35,15,4,3,1⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,5⟩, ⟨23,17,4,3,6⟩, ⟨18,21,4,3,4⟩, ⟨8,27,4,3,4⟩, ⟨64,1,7,5,4⟩, ⟨77,2,7,5,1⟩]

theorem node432_checked : bitCheck 90 31 bank node432 (49 :: 79 :: 57 :: 66 :: sites word true) (73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node433 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨55,1,4,3,1⟩, ⟨76,1,4,3,1⟩, ⟨77,1,4,3,1⟩, ⟨65,2,4,3,1⟩, ⟨79,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨75,4,4,3,2⟩, ⟨58,6,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨44,12,4,3,1⟩, ⟨40,13,4,3,2⟩, ⟨23,16,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨8,27,4,3,2⟩, ⟨64,1,7,5,1⟩]

theorem node433_checked : bitCheck 90 31 bank node433 (79 :: 57 :: 66 :: sites word true) (49 :: 73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node431 : Certificate := .split 49 node432 node433

theorem node431_checked : bitCheck 90 31 bank node431 (79 :: 57 :: 66 :: sites word true) (73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node432_checked, node433_checked⟩

def node435 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨62,2,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨61,5,4,3,1⟩, ⟨66,5,4,3,2⟩, ⟨65,6,4,3,1⟩, ⟨69,6,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨57,7,4,3,2⟩, ⟨42,8,4,3,2⟩, ⟨57,10,4,3,2⟩, ⟨58,10,4,3,1⟩, ⟨49,11,4,3,2⟩, ⟨25,12,4,3,1⟩, ⟨43,13,4,3,1⟩, ⟨44,13,4,3,2⟩, ⟨43,14,4,3,3⟩, ⟨23,16,4,3,2⟩, ⟨39,16,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨35,18,4,3,1⟩, ⟨18,19,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,1⟩, ⟨65,1,7,5,1⟩, ⟨35,9,7,5,2⟩]

theorem node435_checked : bitCheck 90 31 bank node435 (71 :: 57 :: 66 :: sites word true) (79 :: 73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node436 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨64,1,4,3,1⟩, ⟨65,1,4,3,1⟩, ⟨76,2,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨57,4,4,3,1⟩, ⟨70,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨36,7,4,3,3⟩, ⟨58,9,4,3,1⟩, ⟨58,10,4,3,2⟩, ⟨42,11,4,3,2⟩, ⟨44,11,4,3,3⟩, ⟨23,13,4,3,1⟩, ⟨43,13,4,3,1⟩, ⟨44,13,4,3,2⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,3⟩, ⟨8,27,4,3,2⟩]

theorem node436_checked : bitCheck 90 31 bank node436 (57 :: 66 :: sites word true) (71 :: 79 :: 73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node434 : Certificate := .split 71 node435 node436

theorem node434_checked : bitCheck 90 31 bank node434 (57 :: 66 :: sites word true) (79 :: 73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node435_checked, node436_checked⟩

def node430 : Certificate := .split 79 node431 node434

theorem node430_checked : bitCheck 90 31 bank node430 (57 :: 66 :: sites word true) (73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node431_checked, node434_checked⟩

def node438 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨64,1,4,3,8⟩, ⟨76,1,4,3,1⟩, ⟨60,2,4,3,1⟩, ⟨74,2,4,3,1⟩, ⟨81,2,4,3,3⟩, ⟨83,2,4,3,5⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨66,4,4,3,7⟩, ⟨56,5,4,3,5⟩, ⟨61,5,4,3,5⟩, ⟨44,6,4,3,3⟩, ⟨70,6,4,3,1⟩, ⟨35,7,4,3,10⟩, ⟨42,8,4,3,7⟩, ⟨56,9,4,3,2⟩, ⟨58,9,4,3,2⟩, ⟨60,9,4,3,1⟩, ⟨55,11,4,3,9⟩, ⟨44,12,4,3,9⟩, ⟨40,13,4,3,9⟩, ⟨43,13,4,3,9⟩, ⟨25,15,4,3,1⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨36,17,4,3,1⟩, ⟨18,19,4,3,10⟩, ⟨18,21,4,3,7⟩, ⟨8,27,4,3,5⟩, ⟨56,2,7,5,1⟩]

theorem node438_checked : bitCheck 90 31 bank node438 (56 :: 66 :: sites word true) (57 :: 73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node440 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨76,2,4,3,1⟩, ⟨65,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨68,7,4,3,1⟩, ⟨42,8,4,3,1⟩, ⟨58,8,4,3,1⟩, ⟨35,9,4,3,2⟩, ⟨42,11,4,3,1⟩, ⟨55,11,4,3,2⟩, ⟨25,12,4,3,2⟩, ⟨40,13,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨36,14,4,3,1⟩, ⟨35,15,4,3,1⟩, ⟨37,16,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,1⟩, ⟨25,17,4,3,1⟩, ⟨36,17,4,3,2⟩, ⟨35,18,4,3,1⟩, ⟨18,21,4,3,2⟩]

theorem node440_checked : bitCheck 90 31 bank node440 (53 :: 66 :: sites word true) (56 :: 57 :: 73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node441 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨65,1,4,3,7⟩, ⟨66,1,4,3,3⟩, ⟨74,1,4,3,3⟩, ⟨60,2,4,3,9⟩, ⟨83,2,4,3,2⟩, ⟨79,3,4,3,6⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,24⟩, ⟨66,4,4,3,6⟩, ⟨75,4,4,3,4⟩, ⟨60,5,4,3,1⟩, ⟨37,6,4,3,6⟩, ⟨70,6,4,3,3⟩, ⟨62,7,4,3,4⟩, ⟨42,8,4,3,23⟩, ⟨58,8,4,3,1⟩, ⟨60,9,4,3,4⟩, ⟨55,10,4,3,1⟩, ⟨44,11,4,3,6⟩, ⟨55,11,4,3,1⟩, ⟨25,12,4,3,14⟩, ⟨23,13,4,3,4⟩, ⟨36,14,4,3,1⟩, ⟨23,16,4,3,10⟩, ⟨1,17,4,3,24⟩, ⟨8,17,4,3,24⟩, ⟨23,19,4,3,10⟩, ⟨18,21,4,3,10⟩, ⟨8,27,4,3,7⟩, ⟨64,1,26,15,14⟩]

theorem node441_checked : bitCheck 90 31 bank node441 (66 :: sites word true) (53 :: 56 :: 57 :: 73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node439 : Certificate := .split 53 node440 node441

theorem node439_checked : bitCheck 90 31 bank node439 (66 :: sites word true) (56 :: 57 :: 73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node440_checked, node441_checked⟩

def node437 : Certificate := .split 56 node438 node439

theorem node437_checked : bitCheck 90 31 bank node437 (66 :: sites word true) (57 :: 73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node438_checked, node439_checked⟩

def node429 : Certificate := .split 57 node430 node437

theorem node429_checked : bitCheck 90 31 bank node429 (66 :: sites word true) (73 :: 84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node430_checked, node437_checked⟩

def node423 : Certificate := .split 73 node424 node429

theorem node423_checked : bitCheck 90 31 bank node423 (66 :: sites word true) (84 :: 54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node424_checked, node429_checked⟩

def node397 : Certificate := .split 84 node398 node423

theorem node397_checked : bitCheck 90 31 bank node397 (66 :: sites word true) (54 :: 72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node398_checked, node423_checked⟩

def node393 : Certificate := .split 54 node394 node397

theorem node393_checked : bitCheck 90 31 bank node393 (66 :: sites word true) (72 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node394_checked, node397_checked⟩

def node361 : Certificate := .split 72 node362 node393

theorem node361_checked : bitCheck 90 31 bank node361 (66 :: sites word true) (86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node362_checked, node393_checked⟩

def node445 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨54,1,4,3,2⟩, ⟨77,1,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨55,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨39,5,4,3,2⟩, ⟨73,5,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨35,9,4,3,1⟩, ⟨57,10,4,3,1⟩, ⟨42,11,4,3,1⟩, ⟨43,11,4,3,2⟩, ⟨43,12,4,3,1⟩, ⟨40,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,2⟩, ⟨43,15,4,3,1⟩, ⟨23,16,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,2⟩, ⟨8,27,4,3,1⟩]

theorem node445_checked : bitCheck 90 31 bank node445 (54 :: 57 :: 55 :: sites word true) (66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node447 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨76,1,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨65,4,4,3,2⟩, ⟨72,4,4,3,1⟩, ⟨68,5,4,3,2⟩, ⟨37,6,4,3,3⟩, ⟨36,7,4,3,3⟩, ⟨57,8,4,3,1⟩, ⟨60,8,4,3,1⟩, ⟨55,9,4,3,3⟩, ⟨43,12,4,3,1⟩, ⟨25,14,4,3,2⟩, ⟨25,15,4,3,3⟩, ⟨42,15,4,3,2⟩, ⟨43,15,4,3,3⟩, ⟨23,16,4,3,3⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,3⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,2⟩]

theorem node447_checked : bitCheck 90 31 bank node447 (73 :: 57 :: 55 :: sites word true) (54 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node448 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨55,1,4,3,5⟩, ⟨76,1,4,3,2⟩, ⟨82,1,4,3,5⟩, ⟨76,2,4,3,1⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,7⟩, ⟨57,4,4,3,6⟩, ⟨37,6,4,3,10⟩, ⟨36,7,4,3,10⟩, ⟨55,7,4,3,2⟩, ⟨55,10,4,3,3⟩, ⟨57,10,4,3,2⟩, ⟨58,10,4,3,5⟩, ⟨42,11,4,3,7⟩, ⟨43,12,4,3,6⟩, ⟨53,12,4,3,1⟩, ⟨42,13,4,3,2⟩, ⟨43,13,4,3,2⟩, ⟨44,13,4,3,3⟩, ⟨25,14,4,3,2⟩, ⟨25,15,4,3,7⟩, ⟨42,15,4,3,7⟩, ⟨23,16,4,3,10⟩, ⟨1,17,4,3,7⟩, ⟨8,17,4,3,10⟩, ⟨23,17,4,3,10⟩, ⟨23,19,4,3,4⟩, ⟨18,21,4,3,7⟩, ⟨8,27,4,3,8⟩, ⟨77,1,7,5,1⟩, ⟨36,4,14,9,3⟩, ⟨76,1,14,9,1⟩]

theorem node448_checked : bitCheck 90 31 bank node448 (57 :: 55 :: sites word true) (73 :: 54 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node446 : Certificate := .split 73 node447 node448

theorem node446_checked : bitCheck 90 31 bank node446 (57 :: 55 :: sites word true) (54 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node447_checked, node448_checked⟩

def node444 : Certificate := .split 54 node445 node446

theorem node444_checked : bitCheck 90 31 bank node444 (57 :: 55 :: sites word true) (66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node445_checked, node446_checked⟩

def node452 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨72,1,4,3,1⟩, ⟨74,1,4,3,4⟩, ⟨82,1,4,3,1⟩, ⟨83,2,4,3,5⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨60,4,4,3,1⟩, ⟨35,5,4,3,1⟩, ⟨67,5,4,3,1⟩, ⟨37,6,4,3,6⟩, ⟨55,7,4,3,1⟩, ⟨67,7,4,3,1⟩, ⟨68,7,4,3,1⟩, ⟨58,9,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨25,10,7,5,6⟩, ⟨43,12,4,3,6⟩, ⟨42,13,4,3,1⟩, ⟨25,14,4,3,2⟩, ⟨36,14,4,3,5⟩, ⟨40,14,4,3,3⟩, ⟨25,15,4,3,6⟩, ⟨43,15,4,3,5⟩, ⟨23,16,4,3,6⟩, ⟨37,16,4,3,4⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨18,18,4,3,3⟩, ⟨18,19,4,3,6⟩, ⟨23,19,4,3,6⟩, ⟨18,21,4,3,4⟩, ⟨18,22,4,3,5⟩]

theorem node452_checked : bitCheck 90 31 bank node452 (75 :: 85 :: 67 :: 55 :: sites word true) (57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node453 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨83,2,4,3,13⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,15⟩, ⟨65,4,4,3,7⟩, ⟨50,5,4,3,9⟩, ⟨67,5,4,3,8⟩, ⟨73,5,4,3,3⟩, ⟨37,6,4,3,16⟩, ⟨55,6,4,3,5⟩, ⟨67,7,4,3,8⟩, ⟨61,8,4,3,1⟩, ⟨58,9,4,3,15⟩, ⟨60,9,4,3,3⟩, ⟨44,10,4,3,8⟩, ⟨56,11,4,3,2⟩, ⟨43,12,4,3,16⟩, ⟨44,12,4,3,5⟩, ⟨42,13,4,3,6⟩, ⟨43,13,4,3,5⟩, ⟨25,14,4,3,16⟩, ⟨36,14,4,3,7⟩, ⟨40,14,4,3,3⟩, ⟨25,15,4,3,16⟩, ⟨43,15,4,3,1⟩, ⟨23,16,4,3,16⟩, ⟨40,16,4,3,3⟩, ⟨1,17,4,3,15⟩, ⟨8,17,4,3,16⟩, ⟨18,18,4,3,4⟩, ⟨23,19,4,3,10⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,15⟩, ⟨8,27,4,3,1⟩, ⟨36,4,14,9,1⟩]

theorem node453_checked : bitCheck 90 31 bank node453 (85 :: 67 :: 55 :: sites word true) (75 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node451 : Certificate := .split 75 node452 node453

theorem node451_checked : bitCheck 90 31 bank node451 (85 :: 67 :: 55 :: sites word true) (57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node452_checked, node453_checked⟩

def node455 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨74,1,4,3,1⟩, ⟨55,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨50,5,4,3,1⟩, ⟨67,5,4,3,1⟩, ⟨37,6,4,3,2⟩, ⟨55,6,4,3,2⟩, ⟨67,7,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨50,11,4,3,1⟩, ⟨54,11,4,3,1⟩, ⟨56,11,4,3,1⟩, ⟨43,12,4,3,2⟩, ⟨42,13,4,3,1⟩, ⟨25,14,4,3,2⟩, ⟨25,15,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨23,16,4,3,2⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,19,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨25,21,4,3,1⟩, ⟨18,22,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node455_checked : bitCheck 90 31 bank node455 (61 :: 67 :: 55 :: sites word true) (85 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node456 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨74,3,4,3,5⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨64,4,4,3,1⟩, ⟨50,5,4,3,6⟩, ⟨72,5,4,3,4⟩, ⟨37,6,4,3,8⟩, ⟨69,6,4,3,1⟩, ⟨40,9,4,3,2⟩, ⟨55,9,4,3,2⟩, ⟨56,9,4,3,1⟩, ⟨60,9,4,3,3⟩, ⟨44,10,4,3,1⟩, ⟨43,11,4,3,2⟩, ⟨54,11,4,3,2⟩, ⟨43,12,4,3,10⟩, ⟨42,13,4,3,7⟩, ⟨43,13,4,3,1⟩, ⟨25,14,4,3,10⟩, ⟨36,14,4,3,4⟩, ⟨25,15,4,3,10⟩, ⟨39,15,4,3,5⟩, ⟨43,15,4,3,8⟩, ⟨23,16,4,3,10⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨18,19,4,3,8⟩, ⟨18,21,4,3,2⟩, ⟨8,27,4,3,10⟩, ⟨72,2,7,5,3⟩, ⟨64,4,7,5,2⟩]

theorem node456_checked : bitCheck 90 31 bank node456 (67 :: 55 :: sites word true) (61 :: 85 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node454 : Certificate := .split 61 node455 node456

theorem node454_checked : bitCheck 90 31 bank node454 (67 :: 55 :: sites word true) (85 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node455_checked, node456_checked⟩

def node450 : Certificate := .split 85 node451 node454

theorem node450_checked : bitCheck 90 31 bank node450 (67 :: 55 :: sites word true) (57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node451_checked, node454_checked⟩

def node459 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨53,1,4,3,1⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨77,4,4,3,1⟩, ⟨37,6,4,3,1⟩, ⟨44,6,4,3,1⟩, ⟨56,8,4,3,1⟩, ⟨56,9,4,3,1⟩, ⟨42,13,4,3,1⟩, ⟨43,13,4,3,1⟩, ⟨25,15,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨23,16,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨25,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨18,21,4,3,1⟩]

theorem node459_checked : bitCheck 90 31 bank node459 (81 :: 56 :: 55 :: sites word true) (67 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node460 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨53,1,4,3,3⟩, ⟨76,1,4,3,1⟩, ⟨72,2,4,3,2⟩, ⟨83,2,4,3,3⟩, ⟨55,3,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,3⟩, ⟨50,5,4,3,3⟩, ⟨72,5,4,3,1⟩, ⟨37,6,4,3,4⟩, ⟨56,9,4,3,1⟩, ⟨44,10,4,3,1⟩, ⟨44,12,4,3,3⟩, ⟨43,13,4,3,3⟩, ⟨36,14,4,3,1⟩, ⟨25,15,4,3,4⟩, ⟨43,15,4,3,3⟩, ⟨23,16,4,3,4⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,4⟩, ⟨25,18,4,3,3⟩, ⟨18,19,4,3,4⟩, ⟨18,22,4,3,3⟩, ⟨8,27,4,3,1⟩, ⟨36,4,14,9,1⟩]

theorem node460_checked : bitCheck 90 31 bank node460 (56 :: 55 :: sites word true) (81 :: 67 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node458 : Certificate := .split 81 node459 node460

theorem node458_checked : bitCheck 90 31 bank node458 (56 :: 55 :: sites word true) (67 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node459_checked, node460_checked⟩

def node462 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨74,1,4,3,1⟩, ⟨82,1,4,3,1⟩, ⟨58,2,4,3,1⟩, ⟨55,3,4,3,1⟩, ⟨74,3,4,3,3⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨60,4,4,3,1⟩, ⟨50,5,4,3,6⟩, ⟨37,6,4,3,6⟩, ⟨36,8,4,3,6⟩, ⟨60,8,4,3,3⟩, ⟨35,9,4,3,1⟩, ⟨60,9,4,3,4⟩, ⟨42,11,4,3,3⟩, ⟨40,14,4,3,2⟩, ⟨25,15,4,3,6⟩, ⟨43,15,4,3,4⟩, ⟨23,16,4,3,6⟩, ⟨37,16,4,3,2⟩, ⟨8,17,4,3,6⟩, ⟨18,18,4,3,3⟩, ⟨25,18,4,3,4⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,4⟩, ⟨8,27,4,3,4⟩, ⟨72,1,18,11,2⟩]

theorem node462_checked : bitCheck 90 31 bank node462 (60 :: 55 :: sites word true) (56 :: 67 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node463 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨74,1,4,3,2⟩, ⟨72,2,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨55,3,4,3,3⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨61,4,4,3,1⟩, ⟨75,4,4,3,1⟩, ⟨72,5,4,3,3⟩, ⟨37,6,4,3,8⟩, ⟨68,7,4,3,2⟩, ⟨35,9,4,3,4⟩, ⟨44,10,4,3,2⟩, ⟨58,10,4,3,1⟩, ⟨43,11,4,3,2⟩, ⟨42,13,4,3,5⟩, ⟨36,14,4,3,3⟩, ⟨25,15,4,3,8⟩, ⟨35,15,4,3,5⟩, ⟨39,15,4,3,3⟩, ⟨43,15,4,3,4⟩, ⟨23,16,4,3,8⟩, ⟨37,16,4,3,4⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,4⟩, ⟨18,22,4,3,2⟩, ⟨8,27,4,3,2⟩, ⟨72,1,18,11,3⟩]

theorem node463_checked : bitCheck 90 31 bank node463 (55 :: sites word true) (60 :: 56 :: 67 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node461 : Certificate := .split 60 node462 node463

theorem node461_checked : bitCheck 90 31 bank node461 (55 :: sites word true) (56 :: 67 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node462_checked, node463_checked⟩

def node457 : Certificate := .split 56 node458 node461

theorem node457_checked : bitCheck 90 31 bank node457 (55 :: sites word true) (67 :: 57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node458_checked, node461_checked⟩

def node449 : Certificate := .split 67 node450 node457

theorem node449_checked : bitCheck 90 31 bank node449 (55 :: sites word true) (57 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node450_checked, node457_checked⟩

def node443 : Certificate := .split 57 node444 node449

theorem node443_checked : bitCheck 90 31 bank node443 (55 :: sites word true) (66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node444_checked, node449_checked⟩

def node468 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨72,1,4,3,1⟩, ⟨75,1,4,3,2⟩, ⟨82,1,4,3,3⟩, ⟨69,2,4,3,3⟩, ⟨71,2,4,3,1⟩, ⟨81,2,4,3,1⟩, ⟨36,4,4,3,4⟩, ⟨61,4,4,3,1⟩, ⟨75,4,4,3,3⟩, ⟨60,5,4,3,2⟩, ⟨68,5,4,3,4⟩, ⟨73,5,4,3,4⟩, ⟨25,11,4,3,4⟩, ⟨43,11,4,3,1⟩, ⟨44,13,4,3,2⟩, ⟨25,14,4,3,4⟩, ⟨36,14,4,3,4⟩, ⟨1,17,4,3,4⟩, ⟨8,17,4,3,4⟩, ⟨23,17,4,3,2⟩, ⟨18,18,4,3,3⟩, ⟨18,19,4,3,4⟩, ⟨23,19,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,4⟩, ⟨8,27,4,3,4⟩, ⟨73,1,12,8,1⟩]

theorem node468_checked : bitCheck 90 31 bank node468 (73 :: 83 :: 78 :: 75 :: sites word true) (55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node470 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨75,1,4,3,5⟩, ⟨83,2,4,3,5⟩, ⟨69,3,4,3,8⟩, ⟨75,3,4,3,5⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,8⟩, ⟨71,4,4,3,3⟩, ⟨39,5,4,3,6⟩, ⟨60,5,4,3,8⟩, ⟨36,7,7,5,3⟩, ⟨68,7,4,3,5⟩, ⟨58,10,4,3,3⟩, ⟨25,11,4,3,5⟩, ⟨25,12,4,3,2⟩, ⟨25,14,4,3,8⟩, ⟨36,14,4,3,5⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨23,17,4,3,5⟩, ⟨37,17,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,8⟩, ⟨23,19,4,3,5⟩, ⟨8,27,4,3,8⟩, ⟨74,1,16,10,3⟩]

theorem node470_checked : bitCheck 90 31 bank node470 (89 :: 83 :: 78 :: 75 :: sites word true) (73 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node471 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨75,1,4,3,4⟩, ⟨82,1,4,3,4⟩, ⟨81,2,4,3,2⟩, ⟨69,3,4,3,6⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨70,4,4,3,2⟩, ⟨71,4,4,3,2⟩, ⟨75,4,4,3,4⟩, ⟨39,5,4,3,3⟩, ⟨60,5,4,3,2⟩, ⟨65,6,4,3,2⟩, ⟨36,7,7,5,2⟩, ⟨54,8,4,3,1⟩, ⟨58,10,4,3,6⟩, ⟨43,11,4,3,2⟩, ⟨23,13,4,3,3⟩, ⟨25,14,4,3,6⟩, ⟨36,14,4,3,4⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨23,17,4,3,4⟩, ⟨18,19,4,3,6⟩, ⟨23,19,4,3,6⟩, ⟨18,21,4,3,4⟩, ⟨18,22,4,3,2⟩]

theorem node471_checked : bitCheck 90 31 bank node471 (83 :: 78 :: 75 :: sites word true) (89 :: 73 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node469 : Certificate := .split 89 node470 node471

theorem node469_checked : bitCheck 90 31 bank node469 (83 :: 78 :: 75 :: sites word true) (73 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node470_checked, node471_checked⟩

def node467 : Certificate := .split 73 node468 node469

theorem node467_checked : bitCheck 90 31 bank node467 (83 :: 78 :: 75 :: sites word true) (55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node468_checked, node469_checked⟩

def node473 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨67,1,4,3,1⟩, ⟨75,1,4,3,6⟩, ⟨65,2,4,3,2⟩, ⟨76,2,4,3,2⟩, ⟨78,2,4,3,1⟩, ⟨69,3,4,3,8⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨70,4,4,3,3⟩, ⟨39,5,4,3,1⟩, ⟨65,5,4,3,3⟩, ⟨69,6,4,3,4⟩, ⟨36,7,7,5,3⟩, ⟨40,9,4,3,1⟩, ⟨60,9,4,3,4⟩, ⟨58,10,4,3,7⟩, ⟨25,14,4,3,1⟩, ⟨36,14,4,3,5⟩, ⟨39,15,4,3,7⟩, ⟨37,16,4,3,7⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨23,17,4,3,5⟩, ⟨25,18,4,3,7⟩, ⟨18,19,4,3,8⟩, ⟨23,19,4,3,1⟩, ⟨18,21,4,3,4⟩, ⟨1,24,4,3,6⟩, ⟨8,27,4,3,8⟩, ⟨65,2,7,5,2⟩]

theorem node473_checked : bitCheck 90 31 bank node473 (69 :: 78 :: 75 :: sites word true) (83 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node475 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨75,1,4,3,1⟩, ⟨75,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨70,4,4,3,1⟩, ⟨60,5,4,3,1⟩, ⟨70,5,4,3,1⟩, ⟨36,7,7,5,1⟩, ⟨58,10,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨1,17,4,3,1⟩, ⟨8,17,4,3,1⟩, ⟨36,17,4,3,1⟩, ⟨18,18,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨18,19,4,3,1⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,1⟩]

theorem node475_checked : bitCheck 90 31 bank node475 (70 :: 78 :: 75 :: sites word true) (69 :: 83 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node476 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨75,1,4,3,6⟩, ⟨78,2,4,3,1⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨39,5,4,3,1⟩, ⟨58,7,4,3,1⟩, ⟨64,7,4,3,5⟩, ⟨68,7,4,3,4⟩, ⟨58,10,4,3,2⟩, ⟨25,12,4,3,2⟩, ⟨25,14,4,3,6⟩, ⟨35,15,4,3,5⟩, ⟨43,15,4,3,3⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨23,17,4,3,6⟩, ⟨18,18,4,3,5⟩, ⟨25,18,4,3,4⟩, ⟨18,19,4,3,6⟩, ⟨18,21,4,3,6⟩, ⟨18,22,4,3,4⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,2⟩]

theorem node476_checked : bitCheck 90 31 bank node476 (78 :: 75 :: sites word true) (70 :: 69 :: 83 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node474 : Certificate := .split 70 node475 node476

theorem node474_checked : bitCheck 90 31 bank node474 (78 :: 75 :: sites word true) (69 :: 83 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node475_checked, node476_checked⟩

def node472 : Certificate := .split 69 node473 node474

theorem node472_checked : bitCheck 90 31 bank node472 (78 :: 75 :: sites word true) (83 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node473_checked, node474_checked⟩

def node466 : Certificate := .split 83 node467 node472

theorem node466_checked : bitCheck 90 31 bank node466 (78 :: 75 :: sites word true) (55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node467_checked, node472_checked⟩

def node480 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨74,1,4,3,8⟩, ⟨83,2,4,3,7⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨60,4,4,3,2⟩, ⟨67,4,4,3,5⟩, ⟨75,4,4,3,1⟩, ⟨36,7,4,3,8⟩, ⟨68,7,4,3,6⟩, ⟨36,8,4,3,8⟩, ⟨40,9,4,3,3⟩, ⟨40,10,4,3,8⟩, ⟨39,11,4,3,6⟩, ⟨42,11,4,3,6⟩, ⟨49,11,4,3,1⟩, ⟨25,12,4,3,2⟩, ⟨35,15,4,3,8⟩, ⟨39,15,4,3,8⟩, ⟨43,15,4,3,5⟩, ⟨8,17,4,3,8⟩, ⟨35,18,4,3,2⟩, ⟨18,19,4,3,8⟩, ⟨18,21,4,3,8⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,8⟩]

theorem node480_checked : bitCheck 90 31 bank node480 (60 :: 50 :: 89 :: 75 :: sites word true) (78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node481 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨74,1,4,3,2⟩, ⟨83,2,4,3,5⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨77,4,4,3,2⟩, ⟨39,5,4,3,12⟩, ⟨65,5,4,3,2⟩, ⟨74,5,4,3,6⟩, ⟨58,6,4,3,8⟩, ⟨69,6,4,3,4⟩, ⟨71,6,4,3,4⟩, ⟨36,7,4,3,16⟩, ⟨67,7,4,3,2⟩, ⟨68,7,4,3,10⟩, ⟨39,11,4,3,10⟩, ⟨42,11,4,3,3⟩, ⟨25,12,4,3,4⟩, ⟨25,14,4,3,8⟩, ⟨35,15,4,3,8⟩, ⟨39,15,4,3,4⟩, ⟨43,15,4,3,8⟩, ⟨37,16,4,3,1⟩, ⟨1,17,4,3,16⟩, ⟨8,17,4,3,16⟩, ⟨25,18,4,3,3⟩, ⟨35,18,4,3,5⟩, ⟨18,19,4,3,16⟩, ⟨8,27,4,3,16⟩, ⟨65,4,7,5,1⟩, ⟨67,2,12,8,1⟩, ⟨68,1,22,13,1⟩, ⟨64,1,26,15,5⟩]

theorem node481_checked : bitCheck 90 31 bank node481 (50 :: 89 :: 75 :: sites word true) (60 :: 78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node479 : Certificate := .split 60 node480 node481

theorem node479_checked : bitCheck 90 31 bank node479 (50 :: 89 :: 75 :: sites word true) (78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node480_checked, node481_checked⟩

def node482 : Certificate := .dual 120 [⟨35,1,12,8,120⟩, ⟨74,1,4,3,9⟩, ⟨83,2,4,3,18⟩, ⟨35,4,4,3,120⟩, ⟨36,4,4,3,120⟩, ⟨76,4,4,3,55⟩, ⟨60,5,4,3,83⟩, ⟨58,6,4,3,9⟩, ⟨71,6,4,3,18⟩, ⟨58,7,4,3,9⟩, ⟨68,7,4,3,92⟩, ⟨40,9,4,3,65⟩, ⟨42,11,4,3,111⟩, ⟨43,11,4,3,18⟩, ⟨25,12,4,3,55⟩, ⟨53,12,4,3,9⟩, ⟨43,14,4,3,18⟩, ⟨39,15,4,3,37⟩, ⟨42,15,4,3,18⟩, ⟨43,15,4,3,37⟩, ⟨1,17,4,3,120⟩, ⟨8,17,4,3,120⟩, ⟨23,17,4,3,83⟩, ⟨18,18,4,3,65⟩, ⟨25,18,4,3,28⟩, ⟨18,19,4,3,120⟩, ⟨23,19,4,3,37⟩, ⟨18,21,4,3,37⟩, ⟨8,27,4,3,120⟩, ⟨67,2,12,8,55⟩, ⟨68,1,22,13,28⟩]

theorem node482_checked : bitCheck 90 31 bank node482 (89 :: 75 :: sites word true) (50 :: 78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node478 : Certificate := .split 50 node479 node482

theorem node478_checked : bitCheck 90 31 bank node478 (89 :: 75 :: sites word true) (78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node479_checked, node482_checked⟩

def node485 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨67,1,4,3,2⟩, ⟨74,1,4,3,10⟩, ⟨58,3,4,3,2⟩, ⟨61,3,4,3,2⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨60,4,4,3,4⟩, ⟨75,4,4,3,4⟩, ⟨39,5,4,3,4⟩, ⟨60,5,4,3,2⟩, ⟨67,5,4,3,6⟩, ⟨70,5,4,3,4⟩, ⟨36,7,4,3,8⟩, ⟨43,7,4,3,2⟩, ⟨40,9,4,3,6⟩, ⟨25,14,4,3,10⟩, ⟨40,14,4,3,4⟩, ⟨43,15,4,3,2⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨37,17,4,3,2⟩, ⟨18,19,4,3,10⟩, ⟨23,19,4,3,6⟩, ⟨18,21,4,3,4⟩, ⟨25,21,4,3,6⟩, ⟨18,22,4,3,10⟩, ⟨65,2,7,5,8⟩, ⟨75,2,7,5,6⟩]

theorem node485_checked : bitCheck 90 31 bank node485 (77 :: 67 :: 75 :: sites word true) (89 :: 78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node486 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨65,2,4,3,5⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨75,4,4,3,5⟩, ⟨60,5,4,3,3⟩, ⟨36,7,4,3,8⟩, ⟨61,7,4,3,5⟩, ⟨64,8,4,3,2⟩, ⟨40,9,4,3,2⟩, ⟨58,9,4,3,5⟩, ⟨44,10,4,3,5⟩, ⟨23,13,4,3,3⟩, ⟨25,14,4,3,8⟩, ⟨43,15,4,3,2⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨18,18,4,3,3⟩, ⟨18,19,4,3,8⟩, ⟨23,19,4,3,3⟩, ⟨18,21,4,3,5⟩, ⟨18,22,4,3,5⟩, ⟨1,24,4,3,3⟩, ⟨67,1,22,13,3⟩]

theorem node486_checked : bitCheck 90 31 bank node486 (67 :: 75 :: sites word true) (77 :: 89 :: 78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node484 : Certificate := .split 77 node485 node486

theorem node484_checked : bitCheck 90 31 bank node484 (67 :: 75 :: sites word true) (89 :: 78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node485_checked, node486_checked⟩

def node488 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨68,1,4,3,2⟩, ⟨74,1,4,3,1⟩, ⟨73,2,4,3,1⟩, ⟨76,3,4,3,1⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨75,4,4,3,2⟩, ⟨39,5,4,3,2⟩, ⟨36,7,4,3,1⟩, ⟨58,7,4,3,1⟩, ⟨42,11,4,3,2⟩, ⟨35,15,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨23,17,4,3,1⟩, ⟨25,18,4,3,2⟩, ⟨18,19,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨18,22,4,3,2⟩]

theorem node488_checked : bitCheck 90 31 bank node488 (79 :: 75 :: sites word true) (67 :: 89 :: 78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node489 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨68,1,4,3,2⟩, ⟨74,1,4,3,5⟩, ⟨82,1,4,3,5⟩, ⟨65,3,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨60,5,4,3,3⟩, ⟨65,6,4,3,1⟩, ⟨69,6,4,3,4⟩, ⟨36,7,4,3,5⟩, ⟨61,7,4,3,1⟩, ⟨60,8,4,3,1⟩, ⟨42,11,4,3,6⟩, ⟨23,13,4,3,6⟩, ⟨43,14,4,3,1⟩, ⟨35,15,4,3,1⟩, ⟨43,15,4,3,6⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨18,18,4,3,6⟩, ⟨18,19,4,3,6⟩, ⟨23,19,4,3,5⟩, ⟨18,21,4,3,2⟩]

theorem node489_checked : bitCheck 90 31 bank node489 (75 :: sites word true) (79 :: 67 :: 89 :: 78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node487 : Certificate := .split 79 node488 node489

theorem node487_checked : bitCheck 90 31 bank node487 (75 :: sites word true) (67 :: 89 :: 78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node488_checked, node489_checked⟩

def node483 : Certificate := .split 67 node484 node487

theorem node483_checked : bitCheck 90 31 bank node483 (75 :: sites word true) (89 :: 78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node484_checked, node487_checked⟩

def node477 : Certificate := .split 89 node478 node483

theorem node477_checked : bitCheck 90 31 bank node477 (75 :: sites word true) (78 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node478_checked, node483_checked⟩

def node465 : Certificate := .split 78 node466 node477

theorem node465_checked : bitCheck 90 31 bank node465 (75 :: sites word true) (55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node466_checked, node477_checked⟩

def node493 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨77,1,4,3,3⟩, ⟨76,3,4,3,2⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨68,5,4,3,1⟩, ⟨35,7,4,3,2⟩, ⟨36,7,7,5,3⟩, ⟨58,7,4,3,1⟩, ⟨57,8,4,3,1⟩, ⟨60,9,4,3,1⟩, ⟨58,10,4,3,2⟩, ⟨43,11,4,3,1⟩, ⟨44,13,4,3,2⟩, ⟨25,14,4,3,3⟩, ⟨42,14,4,3,1⟩, ⟨39,15,4,3,2⟩, ⟨42,15,4,3,2⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨25,18,4,3,3⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,1⟩, ⟨8,27,4,3,3⟩]

theorem node493_checked : bitCheck 90 31 bank node493 (78 :: 57 :: 79 :: sites word true) (75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node494 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨76,3,4,3,1⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨39,5,4,3,3⟩, ⟨36,7,4,3,8⟩, ⟨43,7,4,3,8⟩, ⟨58,7,4,3,1⟩, ⟨40,9,4,3,6⟩, ⟨57,10,4,3,9⟩, ⟨43,11,4,3,7⟩, ⟨44,12,4,3,5⟩, ⟨53,12,4,3,7⟩, ⟨43,13,4,3,11⟩, ⟨44,13,4,3,16⟩, ⟨25,14,4,3,2⟩, ⟨40,14,4,3,4⟩, ⟨43,14,4,3,12⟩, ⟨39,15,4,3,2⟩, ⟨42,15,4,3,7⟩, ⟨43,15,4,3,9⟩, ⟨37,16,4,3,3⟩, ⟨1,17,4,3,16⟩, ⟨8,17,4,3,16⟩, ⟨23,17,4,3,16⟩, ⟨25,18,4,3,16⟩, ⟨18,21,4,3,16⟩, ⟨18,22,4,3,7⟩, ⟨1,24,4,3,7⟩, ⟨8,27,4,3,5⟩, ⟨64,4,7,5,7⟩, ⟨35,9,7,5,4⟩]

theorem node494_checked : bitCheck 90 31 bank node494 (57 :: 79 :: sites word true) (78 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node492 : Certificate := .split 78 node493 node494

theorem node492_checked : bitCheck 90 31 bank node492 (57 :: 79 :: sites word true) (75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node493_checked, node494_checked⟩

def node498 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨77,1,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨70,3,4,3,2⟩, ⟨79,3,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨56,4,4,3,1⟩, ⟨39,5,4,3,4⟩, ⟨64,5,4,3,1⟩, ⟨74,5,4,3,2⟩, ⟨64,6,4,3,1⟩, ⟨71,6,4,3,2⟩, ⟨58,7,4,3,3⟩, ⟨36,8,4,3,4⟩, ⟨60,9,4,3,2⟩, ⟨40,10,4,3,4⟩, ⟨44,12,4,3,2⟩, ⟨25,14,4,3,3⟩, ⟨42,14,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨8,17,4,3,4⟩, ⟨25,18,4,3,4⟩, ⟨35,18,4,3,1⟩, ⟨18,21,4,3,3⟩, ⟨8,27,4,3,4⟩, ⟨64,1,26,15,1⟩]

theorem node498_checked : bitCheck 90 31 bank node498 (89 :: 60 :: 70 :: 79 :: sites word true) (57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node499 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨58,2,4,3,1⟩, ⟨70,3,4,3,1⟩, ⟨79,3,4,3,2⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨58,6,4,3,1⟩, ⟨36,8,4,3,2⟩, ⟨60,9,4,3,2⟩, ⟨40,10,4,3,2⟩, ⟨23,13,4,3,1⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨18,18,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨18,21,4,3,2⟩, ⟨1,24,4,3,1⟩, ⟨65,3,7,5,2⟩]

theorem node499_checked : bitCheck 90 31 bank node499 (60 :: 70 :: 79 :: sites word true) (89 :: 57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node497 : Certificate := .split 89 node498 node499

theorem node497_checked : bitCheck 90 31 bank node497 (60 :: 70 :: 79 :: sites word true) (57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node498_checked, node499_checked⟩

def node500 : Certificate := .dual 120 [⟨35,1,12,8,120⟩, ⟨67,1,4,3,2⟩, ⟨68,1,4,3,55⟩, ⟨76,1,4,3,4⟩, ⟨77,2,4,3,53⟩, ⟨79,2,4,3,19⟩, ⟨68,3,4,3,15⟩, ⟨70,3,4,3,13⟩, ⟨79,3,4,3,32⟩, ⟨35,4,4,3,120⟩, ⟨36,4,4,3,120⟩, ⟨70,4,4,3,19⟩, ⟨39,5,4,3,72⟩, ⟨64,5,4,3,15⟩, ⟨58,6,4,3,34⟩, ⟨35,7,4,3,48⟩, ⟨58,7,4,3,48⟩, ⟨44,10,4,3,23⟩, ⟨25,14,4,3,48⟩, ⟨36,14,4,3,48⟩, ⟨42,14,4,3,72⟩, ⟨35,15,4,3,72⟩, ⟨43,15,4,3,38⟩, ⟨1,17,4,3,120⟩, ⟨8,17,4,3,120⟩, ⟨36,17,4,3,72⟩, ⟨37,17,4,3,2⟩, ⟨18,18,4,3,23⟩, ⟨25,18,4,3,120⟩, ⟨8,27,4,3,120⟩, ⟨67,3,7,5,21⟩, ⟨67,1,22,13,48⟩]

theorem node500_checked : bitCheck 90 31 bank node500 (70 :: 79 :: sites word true) (60 :: 57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node496 : Certificate := .split 60 node497 node500

theorem node496_checked : bitCheck 90 31 bank node496 (70 :: 79 :: sites word true) (57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node497_checked, node500_checked⟩

def node502 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨71,1,4,3,2⟩, ⟨67,2,4,3,1⟩, ⟨83,2,4,3,5⟩, ⟨76,3,4,3,2⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨60,4,4,3,2⟩, ⟨68,4,4,3,5⟩, ⟨35,5,4,3,2⟩, ⟨64,5,4,3,1⟩, ⟨69,5,4,3,5⟩, ⟨72,5,4,3,5⟩, ⟨71,6,4,3,2⟩, ⟨58,7,4,3,9⟩, ⟨40,9,4,3,1⟩, ⟨23,13,4,3,5⟩, ⟨25,14,4,3,8⟩, ⟨36,14,4,3,7⟩, ⟨35,15,4,3,1⟩, ⟨40,16,4,3,10⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨18,18,4,3,10⟩, ⟨25,18,4,3,10⟩, ⟨18,21,4,3,7⟩, ⟨18,22,4,3,2⟩, ⟨1,24,4,3,4⟩, ⟨8,27,4,3,1⟩, ⟨35,9,7,5,2⟩, ⟨68,1,18,11,3⟩]

theorem node502_checked : bitCheck 90 31 bank node502 (72 :: 79 :: sites word true) (70 :: 57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node504 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨77,1,4,3,1⟩, ⟨58,2,4,3,1⟩, ⟨65,2,4,3,1⟩, ⟨62,3,4,3,1⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨44,6,4,3,2⟩, ⟨67,6,4,3,1⟩, ⟨62,7,4,3,1⟩, ⟨35,9,4,3,2⟩, ⟨44,10,4,3,1⟩, ⟨23,13,4,3,2⟩, ⟨43,15,4,3,1⟩, ⟨1,17,4,3,2⟩, ⟨8,17,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨18,21,4,3,1⟩, ⟨18,22,4,3,2⟩, ⟨8,27,4,3,2⟩, ⟨77,1,7,5,1⟩]

theorem node504_checked : bitCheck 90 31 bank node504 (62 :: 79 :: sites word true) (72 :: 70 :: 57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node505 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨76,1,4,3,3⟩, ⟨83,2,4,3,3⟩, ⟨76,3,4,3,6⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨39,5,4,3,1⟩, ⟨64,5,4,3,4⟩, ⟨69,5,4,3,2⟩, ⟨74,5,4,3,4⟩, ⟨65,6,4,3,6⟩, ⟨35,7,4,3,4⟩, ⟨60,8,4,3,1⟩, ⟨40,9,4,3,2⟩, ⟨44,12,4,3,6⟩, ⟨25,14,4,3,8⟩, ⟨36,14,4,3,6⟩, ⟨40,14,4,3,4⟩, ⟨35,15,4,3,4⟩, ⟨39,15,4,3,3⟩, ⟨43,15,4,3,8⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨37,17,4,3,2⟩, ⟨25,18,4,3,10⟩, ⟨35,18,4,3,2⟩, ⟨18,21,4,3,9⟩, ⟨1,24,4,3,2⟩, ⟨77,2,7,5,1⟩]

theorem node505_checked : bitCheck 90 31 bank node505 (79 :: sites word true) (62 :: 72 :: 70 :: 57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node503 : Certificate := .split 62 node504 node505

theorem node503_checked : bitCheck 90 31 bank node503 (79 :: sites word true) (72 :: 70 :: 57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node504_checked, node505_checked⟩

def node501 : Certificate := .split 72 node502 node503

theorem node501_checked : bitCheck 90 31 bank node501 (79 :: sites word true) (70 :: 57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node502_checked, node503_checked⟩

def node495 : Certificate := .split 70 node496 node501

theorem node495_checked : bitCheck 90 31 bank node495 (79 :: sites word true) (57 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node496_checked, node501_checked⟩

def node491 : Certificate := .split 57 node492 node495

theorem node491_checked : bitCheck 90 31 bank node491 (79 :: sites word true) (75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node492_checked, node495_checked⟩

def node507 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨81,1,4,3,5⟩, ⟨82,1,4,3,1⟩, ⟨72,2,4,3,2⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨64,4,4,3,3⟩, ⟨65,6,4,3,5⟩, ⟨35,7,4,3,12⟩, ⟨36,7,4,3,3⟩, ⟨53,8,4,3,1⟩, ⟨60,8,4,3,5⟩, ⟨35,9,4,3,12⟩, ⟨43,11,4,3,1⟩, ⟨53,12,4,3,5⟩, ⟨25,14,4,3,12⟩, ⟨36,14,4,3,9⟩, ⟨40,14,4,3,4⟩, ⟨43,15,4,3,12⟩, ⟨37,16,4,3,11⟩, ⟨1,17,4,3,12⟩, ⟨8,17,4,3,12⟩, ⟨23,17,4,3,9⟩, ⟨36,17,4,3,12⟩, ⟨18,18,4,3,7⟩, ⟨35,18,4,3,7⟩, ⟨23,19,4,3,11⟩, ⟨18,21,4,3,7⟩, ⟨72,2,7,5,1⟩]

theorem node507_checked : bitCheck 90 31 bank node507 (53 :: sites word true) (79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node510 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨69,1,4,3,5⟩, ⟨70,1,4,3,1⟩, ⟨71,1,4,3,2⟩, ⟨82,1,4,3,2⟩, ⟨65,2,4,3,1⟩, ⟨83,2,4,3,1⟩, ⟨65,3,4,3,3⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨64,4,4,3,2⟩, ⟨72,4,4,3,1⟩, ⟨72,5,4,3,3⟩, ⟨65,6,4,3,2⟩, ⟨71,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨40,9,4,3,2⟩, ⟨58,9,4,3,3⟩, ⟨58,10,4,3,1⟩, ⟨39,11,4,3,2⟩, ⟨42,15,4,3,2⟩, ⟨40,16,4,3,5⟩, ⟨1,17,4,3,6⟩, ⟨8,17,4,3,6⟩, ⟨18,18,4,3,6⟩, ⟨23,19,4,3,4⟩, ⟨18,21,4,3,6⟩, ⟨18,22,4,3,2⟩, ⟨1,24,4,3,3⟩, ⟨8,27,4,3,4⟩, ⟨72,2,7,5,1⟩, ⟨36,7,7,5,4⟩]

theorem node510_checked : bitCheck 90 31 bank node510 (71 :: 72 :: sites word true) (53 :: 79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node511 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨82,1,4,3,3⟩, ⟨68,2,4,3,1⟩, ⟨70,2,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨64,4,4,3,1⟩, ⟨65,4,4,3,3⟩, ⟨40,9,4,3,3⟩, ⟨39,11,4,3,1⟩, ⟨36,14,4,3,2⟩, ⟨42,15,4,3,3⟩, ⟨40,16,4,3,3⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨18,18,4,3,3⟩, ⟨23,19,4,3,2⟩, ⟨18,21,4,3,3⟩, ⟨8,27,4,3,3⟩, ⟨68,2,7,5,1⟩]

theorem node511_checked : bitCheck 90 31 bank node511 (72 :: sites word true) (71 :: 53 :: 79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node509 : Certificate := .split 71 node510 node511

theorem node509_checked : bitCheck 90 31 bank node509 (72 :: sites word true) (53 :: 79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node510_checked, node511_checked⟩

def node513 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨67,2,4,3,1⟩, ⟨83,2,4,3,9⟩, ⟨64,3,4,3,1⟩, ⟨67,3,4,3,7⟩, ⟨68,3,4,3,3⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨65,4,4,3,6⟩, ⟨44,6,4,3,2⟩, ⟨64,7,4,3,1⟩, ⟨56,9,4,3,1⟩, ⟨44,10,4,3,1⟩, ⟨43,11,4,3,2⟩, ⟨54,11,4,3,1⟩, ⟨56,11,4,3,1⟩, ⟨43,13,4,3,3⟩, ⟨36,14,4,3,3⟩, ⟨40,14,4,3,7⟩, ⟨42,14,4,3,2⟩, ⟨43,15,4,3,10⟩, ⟨1,17,4,3,10⟩, ⟨8,17,4,3,10⟩, ⟨23,17,4,3,5⟩, ⟨23,19,4,3,10⟩, ⟨18,21,4,3,10⟩, ⟨18,22,4,3,8⟩, ⟨1,24,4,3,10⟩, ⟨36,7,7,5,5⟩]

theorem node513_checked : bitCheck 90 31 bank node513 (73 :: sites word true) (72 :: 53 :: 79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node515 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨83,2,4,3,2⟩, ⟨58,3,4,3,1⟩, ⟨61,3,4,3,1⟩, ⟨68,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨65,6,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨61,8,4,3,1⟩, ⟨58,10,4,3,2⟩, ⟨43,11,4,3,1⟩, ⟨54,11,4,3,1⟩, ⟨25,12,4,3,3⟩, ⟨43,13,4,3,2⟩, ⟨36,14,4,3,1⟩, ⟨42,14,4,3,1⟩, ⟨1,17,4,3,3⟩, ⟨8,17,4,3,3⟩, ⟨23,17,4,3,1⟩, ⟨37,17,4,3,1⟩, ⟨23,19,4,3,3⟩, ⟨18,21,4,3,3⟩, ⟨18,22,4,3,2⟩, ⟨8,27,4,3,1⟩]

theorem node515_checked : bitCheck 90 31 bank node515 (61 :: sites word true) (73 :: 72 :: 53 :: 79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node516 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨67,1,4,3,1⟩, ⟨83,2,4,3,4⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨39,5,4,3,3⟩, ⟨58,6,4,3,2⟩, ⟨70,6,4,3,4⟩, ⟨35,7,4,3,4⟩, ⟨64,7,4,3,2⟩, ⟨40,9,4,3,1⟩, ⟨58,9,4,3,2⟩, ⟨57,10,4,3,4⟩, ⟨58,10,4,3,2⟩, ⟨43,13,4,3,4⟩, ⟨36,14,4,3,3⟩, ⟨42,14,4,3,1⟩, ⟨35,15,4,3,4⟩, ⟨39,15,4,3,3⟩, ⟨1,17,4,3,8⟩, ⟨8,17,4,3,8⟩, ⟨23,17,4,3,4⟩, ⟨37,17,4,3,2⟩, ⟨18,21,4,3,8⟩, ⟨18,22,4,3,4⟩, ⟨8,27,4,3,4⟩, ⟨65,3,7,5,4⟩]

theorem node516_checked : bitCheck 90 31 bank node516 (sites word true) (61 :: 73 :: 72 :: 53 :: 79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by decide +kernel

def node514 : Certificate := .split 61 node515 node516

theorem node514_checked : bitCheck 90 31 bank node514 (sites word true) (73 :: 72 :: 53 :: 79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node515_checked, node516_checked⟩

def node512 : Certificate := .split 73 node513 node514

theorem node512_checked : bitCheck 90 31 bank node512 (sites word true) (72 :: 53 :: 79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node513_checked, node514_checked⟩

def node508 : Certificate := .split 72 node509 node512

theorem node508_checked : bitCheck 90 31 bank node508 (sites word true) (53 :: 79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node509_checked, node512_checked⟩

def node506 : Certificate := .split 53 node507 node508

theorem node506_checked : bitCheck 90 31 bank node506 (sites word true) (79 :: 75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node507_checked, node508_checked⟩

def node490 : Certificate := .split 79 node491 node506

theorem node490_checked : bitCheck 90 31 bank node490 (sites word true) (75 :: 55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node491_checked, node506_checked⟩

def node464 : Certificate := .split 75 node465 node490

theorem node464_checked : bitCheck 90 31 bank node464 (sites word true) (55 :: 66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node465_checked, node490_checked⟩

def node442 : Certificate := .split 55 node443 node464

theorem node442_checked : bitCheck 90 31 bank node442 (sites word true) (66 :: 86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node443_checked, node464_checked⟩

def node360 : Certificate := .split 66 node361 node442

theorem node360_checked : bitCheck 90 31 bank node360 (sites word true) (86 :: 63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node361_checked, node442_checked⟩

def node256 : Certificate := .split 86 node257 node360

theorem node256_checked : bitCheck 90 31 bank node256 (sites word true) (63 :: 51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node257_checked, node360_checked⟩

def node196 : Certificate := .split 63 node197 node256

theorem node196_checked : bitCheck 90 31 bank node196 (sites word true) (51 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node197_checked, node256_checked⟩

def node0 : Certificate := .split 51 node1 node196

theorem node0_checked : bitCheck 90 31 bank node0 (sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node1_checked, node196_checked⟩

theorem right_upper {s : Nat → Bool} (free : Free s 90) (known : Known s word) :
    count s 45 45 ≤ 18 :=
  right_of_verified_cover (word := word) (weight := 13) (goal := 18) (proof := node0)
    (by decide +kernel) node0_checked free known

end OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.H2Pattern928
set_option pp.width 1000
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.H2Pattern928.node0_checked
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.H2Pattern928.right_upper
