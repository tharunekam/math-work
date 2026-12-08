module
prelude
public import H2CoreBounds
import all H3BitmaskDual
import all H3Bank
public section
namespace OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.H2Pattern571
open OMA.Erdos142P23.FourTermInterval.AffineCover
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option pp.width 1000

def word : Nat := 32676154180642

def node4 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨72,1,4,3,9⟩, ⟨68,2,4,3,10⟩, ⟨70,2,4,3,10⟩, ⟨74,3,4,3,6⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨66,4,4,3,4⟩, ⟨70,4,4,3,6⟩, ⟨39,5,4,3,10⟩, ⟨67,5,4,3,4⟩, ⟨70,5,4,3,1⟩, ⟨67,6,4,3,1⟩, ⟨35,8,4,3,6⟩, ⟨54,9,4,3,10⟩, ⟨42,10,4,3,10⟩, ⟨44,10,4,3,10⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨39,15,4,3,10⟩, ⟨44,15,4,3,4⟩, ⟨35,16,4,3,4⟩, ⟨40,16,4,3,10⟩, ⟨20,17,4,3,10⟩, ⟨23,17,4,3,10⟩, ⟨36,17,4,3,10⟩, ⟨25,18,4,3,9⟩, ⟨1,19,4,3,10⟩, ⟨23,19,4,3,1⟩, ⟨20,20,4,3,2⟩, ⟨23,21,4,3,10⟩, ⟨20,23,4,3,6⟩, ⟨10,25,4,3,8⟩]

theorem node4_checked : bitCheck 90 32 bank node4 (54 :: 70 :: 72 :: 74 :: sites word true) (sites word false) = true := by decide +kernel

def node6 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨69,1,4,3,6⟩, ⟨70,1,4,3,1⟩, ⟨72,1,4,3,6⟩, ⟨68,2,4,3,8⟩, ⟨70,2,4,3,7⟩, ⟨81,2,4,3,3⟩, ⟨72,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨66,4,4,3,1⟩, ⟨70,4,4,3,5⟩, ⟨35,7,4,3,8⟩, ⟨56,7,4,3,7⟩, ⟨60,7,4,3,4⟩, ⟨35,8,4,3,7⟩, ⟨56,8,4,3,6⟩, ⟨56,9,4,3,3⟩, ⟨42,10,4,3,8⟩, ⟨43,13,4,3,2⟩, ⟨25,14,4,3,4⟩, ⟨42,14,4,3,7⟩, ⟨5,15,4,3,8⟩, ⟨10,15,4,3,8⟩, ⟨44,15,4,3,1⟩, ⟨35,16,4,3,1⟩, ⟨40,16,4,3,8⟩, ⟨23,17,4,3,8⟩, ⟨36,17,4,3,4⟩, ⟨25,18,4,3,7⟩, ⟨1,19,4,3,8⟩, ⟨23,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨23,21,4,3,5⟩, ⟨20,22,4,3,2⟩, ⟨20,23,4,3,7⟩, ⟨10,25,4,3,4⟩, ⟨70,1,18,11,1⟩]

theorem node6_checked : bitCheck 90 32 bank node6 (56 :: 70 :: 72 :: 74 :: sites word true) (54 :: sites word false) = true := by decide +kernel

def node7 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨69,1,4,3,4⟩, ⟨72,1,4,3,4⟩, ⟨68,2,4,3,6⟩, ⟨70,2,4,3,4⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨62,4,4,3,3⟩, ⟨66,4,4,3,1⟩, ⟨70,4,4,3,3⟩, ⟨63,7,4,3,4⟩, ⟨67,7,4,3,4⟩, ⟨35,8,4,3,2⟩, ⟨36,8,4,3,4⟩, ⟨43,9,4,3,1⟩, ⟨42,10,4,3,3⟩, ⟨10,13,4,3,8⟩, ⟨23,14,4,3,6⟩, ⟨25,14,4,3,2⟩, ⟨5,15,4,3,8⟩, ⟨10,15,4,3,8⟩, ⟨44,15,4,3,6⟩, ⟨23,17,4,3,8⟩, ⟨36,17,4,3,6⟩, ⟨25,18,4,3,4⟩, ⟨1,19,4,3,8⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,1⟩, ⟨23,20,4,3,4⟩, ⟨20,22,4,3,6⟩, ⟨20,23,4,3,2⟩, ⟨10,25,4,3,4⟩, ⟨10,26,4,3,2⟩, ⟨69,1,20,12,2⟩, ⟨64,1,22,13,2⟩]

theorem node7_checked : bitCheck 90 32 bank node7 (70 :: 72 :: 74 :: sites word true) (56 :: 54 :: sites word false) = true := by decide +kernel

def node5 : Certificate := .split 56 node6 node7

theorem node5_checked : bitCheck 90 32 bank node5 (70 :: 72 :: 74 :: sites word true) (54 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node6_checked, node7_checked⟩

def node3 : Certificate := .split 54 node4 node5

theorem node3_checked : bitCheck 90 32 bank node3 (70 :: 72 :: 74 :: sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node4_checked, node5_checked⟩

def node10 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨84,1,4,3,1⟩, ⟨72,2,4,3,3⟩, ⟨63,3,4,3,1⟩, ⟨68,3,4,3,3⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨74,5,4,3,2⟩, ⟨37,7,4,3,3⟩, ⟨35,8,4,3,3⟩, ⟨36,8,4,3,1⟩, ⟨42,9,4,3,1⟩, ⟨54,9,4,3,2⟩, ⟨44,10,4,3,1⟩, ⟨40,11,4,3,3⟩, ⟨52,11,4,3,2⟩, ⟨39,12,4,3,1⟩, ⟨51,12,4,3,2⟩, ⟨10,13,4,3,3⟩, ⟨23,14,4,3,3⟩, ⟨25,14,4,3,3⟩, ⟨5,15,4,3,3⟩, ⟨10,15,4,3,3⟩, ⟨36,15,4,3,1⟩, ⟨40,16,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨25,18,4,3,1⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,3⟩, ⟨20,20,4,3,1⟩, ⟨23,20,4,3,3⟩, ⟨20,22,4,3,2⟩, ⟨20,23,4,3,1⟩]

theorem node10_checked : bitCheck 90 32 bank node10 (63 :: 51 :: 72 :: 74 :: sites word true) (70 :: sites word false) = true := by decide +kernel

def node11 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨71,1,4,3,1⟩, ⟨72,1,4,3,1⟩, ⟨74,1,4,3,1⟩, ⟨72,2,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨69,5,4,3,1⟩, ⟨72,5,4,3,2⟩, ⟨74,5,4,3,1⟩, ⟨37,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨35,9,4,3,3⟩, ⟨42,9,4,3,1⟩, ⟨44,10,4,3,1⟩, ⟨40,11,4,3,1⟩, ⟨10,13,4,3,4⟩, ⟨43,13,4,3,1⟩, ⟨23,14,4,3,4⟩, ⟨25,14,4,3,1⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨36,15,4,3,2⟩, ⟨20,16,4,3,4⟩, ⟨35,16,4,3,3⟩, ⟨40,16,4,3,3⟩, ⟨20,17,4,3,3⟩, ⟨23,17,4,3,4⟩, ⟨25,18,4,3,1⟩, ⟨23,19,4,3,3⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,2⟩, ⟨10,25,4,3,3⟩, ⟨69,3,7,5,1⟩, ⟨72,1,18,11,1⟩]

theorem node11_checked : bitCheck 90 32 bank node11 (51 :: 72 :: 74 :: sites word true) (63 :: 70 :: sites word false) = true := by decide +kernel

def node9 : Certificate := .split 63 node10 node11

theorem node9_checked : bitCheck 90 32 bank node9 (51 :: 72 :: 74 :: sites word true) (70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node10_checked, node11_checked⟩

def node13 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨71,1,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨59,5,4,3,1⟩, ⟨72,5,4,3,1⟩, ⟨36,8,4,3,2⟩, ⟨42,10,4,3,2⟩, ⟨44,10,4,3,1⟩, ⟨52,11,4,3,1⟩, ⟨10,13,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨5,15,4,3,2⟩, ⟨10,15,4,3,2⟩, ⟨20,16,4,3,2⟩, ⟨40,16,4,3,2⟩, ⟨20,17,4,3,1⟩, ⟨23,17,4,3,2⟩, ⟨25,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨1,19,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨23,21,4,3,2⟩, ⟨20,23,4,3,2⟩, ⟨69,3,7,5,1⟩, ⟨72,1,14,9,1⟩]

theorem node13_checked : bitCheck 90 32 bank node13 (52 :: 72 :: 74 :: sites word true) (51 :: 70 :: sites word false) = true := by decide +kernel

def node15 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨72,1,4,3,2⟩, ⟨81,1,4,3,2⟩, ⟨65,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨74,4,4,3,1⟩, ⟨72,5,4,3,2⟩, ⟨35,9,4,3,1⟩, ⟨44,10,4,3,2⟩, ⟨10,13,4,3,3⟩, ⟨43,13,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨40,14,4,3,1⟩, ⟨5,15,4,3,3⟩, ⟨10,15,4,3,3⟩, ⟨44,15,4,3,1⟩, ⟨40,16,4,3,1⟩, ⟨20,17,4,3,1⟩, ⟨23,17,4,3,3⟩, ⟨25,17,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨1,19,4,3,3⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,3⟩, ⟨20,20,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨20,23,4,3,2⟩, ⟨10,25,4,3,2⟩, ⟨10,26,4,3,2⟩, ⟨64,1,24,14,1⟩]

theorem node15_checked : bitCheck 90 32 bank node15 (82 :: 72 :: 74 :: sites word true) (52 :: 51 :: 70 :: sites word false) = true := by decide +kernel

def node16 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨71,1,4,3,3⟩, ⟨72,1,4,3,4⟩, ⟨72,2,4,3,1⟩, ⟨68,3,4,3,6⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨69,4,4,3,2⟩, ⟨62,5,4,3,1⟩, ⟨62,6,4,3,3⟩, ⟨35,9,4,3,4⟩, ⟨44,10,4,3,9⟩, ⟨42,12,4,3,1⟩, ⟨10,13,4,3,12⟩, ⟨25,14,4,3,8⟩, ⟨5,15,4,3,12⟩, ⟨10,15,4,3,12⟩, ⟨39,15,4,3,2⟩, ⟨42,15,4,3,2⟩, ⟨44,15,4,3,4⟩, ⟨40,16,4,3,12⟩, ⟨23,17,4,3,10⟩, ⟨25,17,4,3,8⟩, ⟨25,18,4,3,9⟩, ⟨1,19,4,3,12⟩, ⟨23,19,4,3,3⟩, ⟨20,20,4,3,3⟩, ⟨23,20,4,3,9⟩, ⟨23,21,4,3,9⟩, ⟨20,23,4,3,8⟩, ⟨10,25,4,3,9⟩, ⟨69,3,7,5,5⟩, ⟨62,1,26,15,3⟩]

theorem node16_checked : bitCheck 90 32 bank node16 (72 :: 74 :: sites word true) (82 :: 52 :: 51 :: 70 :: sites word false) = true := by decide +kernel

def node14 : Certificate := .split 82 node15 node16

theorem node14_checked : bitCheck 90 32 bank node14 (72 :: 74 :: sites word true) (52 :: 51 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node15_checked, node16_checked⟩

def node12 : Certificate := .split 52 node13 node14

theorem node12_checked : bitCheck 90 32 bank node12 (72 :: 74 :: sites word true) (51 :: 70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node13_checked, node14_checked⟩

def node8 : Certificate := .split 51 node9 node12

theorem node8_checked : bitCheck 90 32 bank node8 (72 :: 74 :: sites word true) (70 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node9_checked, node12_checked⟩

def node2 : Certificate := .split 70 node3 node8

theorem node2_checked : bitCheck 90 32 bank node2 (72 :: 74 :: sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node3_checked, node8_checked⟩

def node20 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨74,1,4,3,1⟩, ⟨84,1,4,3,2⟩, ⟨73,2,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨62,4,4,3,2⟩, ⟨56,6,4,3,4⟩, ⟨60,7,4,3,2⟩, ⟨43,8,4,3,1⟩, ⟨62,8,4,3,2⟩, ⟨35,9,4,3,4⟩, ⟨40,11,4,3,3⟩, ⟨43,12,4,3,1⟩, ⟨50,12,4,3,4⟩, ⟨10,13,4,3,4⟩, ⟨10,15,4,3,3⟩, ⟨44,15,4,3,2⟩, ⟨20,17,4,3,4⟩, ⟨23,17,4,3,4⟩, ⟨25,17,4,3,1⟩, ⟨35,17,4,3,4⟩, ⟨25,18,4,3,4⟩, ⟨1,19,4,3,4⟩, ⟨25,19,4,3,2⟩, ⟨20,20,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨23,21,4,3,4⟩, ⟨20,22,4,3,4⟩, ⟨20,23,4,3,2⟩, ⟨10,26,4,3,4⟩, ⟨74,1,14,9,2⟩]

theorem node20_checked : bitCheck 90 32 bank node20 (86 :: 79 :: 62 :: 74 :: sites word true) (72 :: sites word false) = true := by decide +kernel

def node21 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨77,1,4,3,2⟩, ⟨78,1,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨62,4,4,3,4⟩, ⟨75,4,4,3,2⟩, ⟨64,5,4,3,3⟩, ⟨74,5,4,3,4⟩, ⟨56,6,4,3,4⟩, ⟨67,6,4,3,2⟩, ⟨36,8,4,3,4⟩, ⟨35,9,4,3,4⟩, ⟨44,10,4,3,1⟩, ⟨40,11,4,3,1⟩, ⟨10,13,4,3,4⟩, ⟨23,14,4,3,3⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨20,17,4,3,3⟩, ⟨23,17,4,3,4⟩, ⟨25,17,4,3,4⟩, ⟨25,18,4,3,4⟩, ⟨1,19,4,3,4⟩, ⟨25,19,4,3,4⟩, ⟨10,26,4,3,4⟩, ⟨75,2,7,5,1⟩, ⟨65,2,12,8,1⟩]

theorem node21_checked : bitCheck 90 32 bank node21 (79 :: 62 :: 74 :: sites word true) (86 :: 72 :: sites word false) = true := by decide +kernel

def node19 : Certificate := .split 86 node20 node21

theorem node19_checked : bitCheck 90 32 bank node19 (79 :: 62 :: 74 :: sites word true) (72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node20_checked, node21_checked⟩

def node23 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨74,1,4,3,1⟩, ⟨84,1,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨62,4,4,3,1⟩, ⟨74,4,4,3,1⟩, ⟨56,6,4,3,1⟩, ⟨60,7,4,3,1⟩, ⟨35,9,4,3,1⟩, ⟨40,11,4,3,1⟩, ⟨50,12,4,3,1⟩, ⟨10,13,4,3,1⟩, ⟨10,15,4,3,1⟩, ⟨44,15,4,3,1⟩, ⟨20,17,4,3,1⟩, ⟨23,17,4,3,1⟩, ⟨35,17,4,3,1⟩, ⟨1,19,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨20,22,4,3,1⟩, ⟨10,26,4,3,1⟩]

theorem node23_checked : bitCheck 90 32 bank node23 (86 :: 62 :: 74 :: sites word true) (79 :: 72 :: sites word false) = true := by decide +kernel

def node25 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨74,1,4,3,1⟩, ⟨67,3,4,3,1⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨56,6,4,3,1⟩, ⟨62,7,4,3,1⟩, ⟨35,9,4,3,1⟩, ⟨40,12,4,3,1⟩, ⟨10,13,4,3,1⟩, ⟨23,14,4,3,1⟩, ⟨5,15,4,3,1⟩, ⟨10,15,4,3,1⟩, ⟨20,17,4,3,1⟩, ⟨23,17,4,3,1⟩, ⟨25,17,4,3,1⟩, ⟨1,19,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,1⟩, ⟨20,23,4,3,1⟩, ⟨10,25,4,3,1⟩, ⟨10,26,4,3,1⟩]

theorem node25_checked : bitCheck 90 32 bank node25 (76 :: 62 :: 74 :: sites word true) (86 :: 79 :: 72 :: sites word false) = true := by decide +kernel

def node26 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨71,2,4,3,3⟩, ⟨68,3,4,3,3⟩, ⟨71,3,4,3,1⟩, ⟨78,3,4,3,10⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨62,4,4,3,10⟩, ⟨56,6,4,3,5⟩, ⟨69,6,4,3,2⟩, ⟨36,8,4,3,1⟩, ⟨61,8,4,3,1⟩, ⟨35,9,4,3,12⟩, ⟨44,10,4,3,12⟩, ⟨40,11,4,3,4⟩, ⟨10,13,4,3,12⟩, ⟨39,13,4,3,2⟩, ⟨43,13,4,3,5⟩, ⟨23,14,4,3,6⟩, ⟨42,14,4,3,2⟩, ⟨5,15,4,3,12⟩, ⟨10,15,4,3,12⟩, ⟨37,15,4,3,5⟩, ⟨44,15,4,3,10⟩, ⟨20,16,4,3,4⟩, ⟨23,17,4,3,12⟩, ⟨1,19,4,3,12⟩, ⟨23,19,4,3,11⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,10⟩, ⟨20,23,4,3,2⟩, ⟨10,25,4,3,11⟩, ⟨10,26,4,3,12⟩, ⟨65,2,7,5,5⟩, ⟨35,8,7,5,2⟩]

theorem node26_checked : bitCheck 90 32 bank node26 (62 :: 74 :: sites word true) (76 :: 86 :: 79 :: 72 :: sites word false) = true := by decide +kernel

def node24 : Certificate := .split 76 node25 node26

theorem node24_checked : bitCheck 90 32 bank node24 (62 :: 74 :: sites word true) (86 :: 79 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node25_checked, node26_checked⟩

def node22 : Certificate := .split 86 node23 node24

theorem node22_checked : bitCheck 90 32 bank node22 (62 :: 74 :: sites word true) (79 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node23_checked, node24_checked⟩

def node18 : Certificate := .split 79 node19 node22

theorem node18_checked : bitCheck 90 32 bank node18 (62 :: 74 :: sites word true) (72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node19_checked, node22_checked⟩

def node30 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨64,1,4,3,1⟩, ⟨64,2,4,3,1⟩, ⟨65,3,4,3,1⟩, ⟨68,3,4,3,1⟩, ⟨74,3,4,3,1⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨59,5,4,3,2⟩, ⟨73,5,4,3,1⟩, ⟨67,7,4,3,1⟩, ⟨35,8,4,3,2⟩, ⟨44,10,4,3,2⟩, ⟨42,11,4,3,2⟩, ⟨44,12,4,3,1⟩, ⟨10,13,4,3,2⟩, ⟨42,14,4,3,1⟩, ⟨45,14,4,3,1⟩, ⟨5,15,4,3,2⟩, ⟨10,15,4,3,2⟩, ⟨44,15,4,3,2⟩, ⟨20,16,4,3,2⟩, ⟨23,17,4,3,2⟩, ⟨25,17,4,3,2⟩, ⟨25,18,4,3,2⟩, ⟨1,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨20,22,4,3,2⟩, ⟨10,25,4,3,2⟩]

theorem node30_checked : bitCheck 90 32 bank node30 (64 :: 59 :: 68 :: 74 :: sites word true) (62 :: 72 :: sites word false) = true := by decide +kernel

def node31 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨65,3,4,3,15⟩, ⟨75,3,4,3,1⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨66,4,4,3,3⟩, ⟨63,5,4,3,2⟩, ⟨73,5,4,3,4⟩, ⟨69,6,4,3,13⟩, ⟨59,7,4,3,9⟩, ⟨61,7,4,3,1⟩, ⟨35,8,4,3,16⟩, ⟨59,9,4,3,15⟩, ⟨42,12,4,3,3⟩, ⟨44,12,4,3,5⟩, ⟨10,13,4,3,16⟩, ⟨25,14,4,3,15⟩, ⟨40,14,4,3,11⟩, ⟨42,14,4,3,11⟩, ⟨5,15,4,3,16⟩, ⟨10,15,4,3,16⟩, ⟨39,15,4,3,2⟩, ⟨44,15,4,3,16⟩, ⟨20,16,4,3,16⟩, ⟨23,17,4,3,16⟩, ⟨25,17,4,3,15⟩, ⟨36,17,4,3,1⟩, ⟨25,18,4,3,15⟩, ⟨1,19,4,3,16⟩, ⟨25,19,4,3,3⟩, ⟨20,20,4,3,1⟩, ⟨23,20,4,3,11⟩, ⟨10,25,4,3,15⟩, ⟨65,1,24,14,1⟩]

theorem node31_checked : bitCheck 90 32 bank node31 (59 :: 68 :: 74 :: sites word true) (64 :: 62 :: 72 :: sites word false) = true := by decide +kernel

def node29 : Certificate := .split 64 node30 node31

theorem node29_checked : bitCheck 90 32 bank node29 (59 :: 68 :: 74 :: sites word true) (62 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node30_checked, node31_checked⟩

def node33 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨68,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨56,4,4,3,2⟩, ⟨68,5,4,3,1⟩, ⟨61,7,4,3,1⟩, ⟨10,13,4,3,3⟩, ⟨43,13,4,3,1⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨40,14,4,3,3⟩, ⟨5,15,4,3,3⟩, ⟨10,15,4,3,3⟩, ⟨36,15,4,3,1⟩, ⟨20,16,4,3,3⟩, ⟨23,17,4,3,3⟩, ⟨36,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨1,19,4,3,3⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,3⟩, ⟨20,22,4,3,1⟩, ⟨20,23,4,3,1⟩, ⟨10,25,4,3,1⟩, ⟨68,1,22,13,1⟩, ⟨64,1,26,15,1⟩]

theorem node33_checked : bitCheck 90 32 bank node33 (82 :: 68 :: 74 :: sites word true) (59 :: 62 :: 72 :: sites word false) = true := by decide +kernel

def node34 : Certificate := .dual 240 [⟨35,1,12,8,240⟩, ⟨73,1,4,3,120⟩, ⟨74,1,4,3,86⟩, ⟨74,2,4,3,17⟩, ⟨68,3,4,3,137⟩, ⟨75,3,4,3,17⟩, ⟨78,3,4,3,17⟩, ⟨35,4,4,3,240⟩, ⟨36,4,4,3,240⟩, ⟨66,4,4,3,17⟩, ⟨63,5,4,3,60⟩, ⟨68,5,4,3,43⟩, ⟨67,7,4,3,189⟩, ⟨60,9,4,3,51⟩, ⟨44,10,4,3,17⟩, ⟨44,12,4,3,189⟩, ⟨10,13,4,3,240⟩, ⟨23,14,4,3,240⟩, ⟨25,14,4,3,51⟩, ⟨42,14,4,3,51⟩, ⟨5,15,4,3,240⟩, ⟨10,15,4,3,240⟩, ⟨39,15,4,3,137⟩, ⟨20,16,4,3,240⟩, ⟨37,16,4,3,34⟩, ⟨20,17,4,3,51⟩, ⟨23,17,4,3,240⟩, ⟨36,17,4,3,154⟩, ⟨37,17,4,3,34⟩, ⟨25,18,4,3,223⟩, ⟨1,19,4,3,240⟩, ⟨23,19,4,3,17⟩, ⟨23,20,4,3,180⟩, ⟨20,22,4,3,223⟩, ⟨20,23,4,3,223⟩, ⟨10,25,4,3,189⟩, ⟨68,1,22,13,17⟩]

theorem node34_checked : bitCheck 90 32 bank node34 (68 :: 74 :: sites word true) (82 :: 59 :: 62 :: 72 :: sites word false) = true := by decide +kernel

def node32 : Certificate := .split 82 node33 node34

theorem node32_checked : bitCheck 90 32 bank node32 (68 :: 74 :: sites word true) (59 :: 62 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node33_checked, node34_checked⟩

def node28 : Certificate := .split 59 node29 node32

theorem node28_checked : bitCheck 90 32 bank node28 (68 :: 74 :: sites word true) (62 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node29_checked, node32_checked⟩

def node37 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨75,3,4,3,2⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨65,4,4,3,2⟩, ⟨73,4,4,3,4⟩, ⟨69,5,4,3,4⟩, ⟨59,6,4,3,2⟩, ⟨69,6,4,3,2⟩, ⟨67,7,4,3,8⟩, ⟨36,8,4,3,4⟩, ⟨65,8,4,3,2⟩, ⟨56,9,4,3,8⟩, ⟨44,10,4,3,4⟩, ⟨42,11,4,3,4⟩, ⟨10,13,4,3,10⟩, ⟨39,13,4,3,6⟩, ⟨23,14,4,3,10⟩, ⟨42,14,4,3,2⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨20,17,4,3,6⟩, ⟨23,17,4,3,10⟩, ⟨25,17,4,3,8⟩, ⟨36,17,4,3,6⟩, ⟨25,18,4,3,4⟩, ⟨1,19,4,3,10⟩, ⟨23,19,4,3,6⟩, ⟨25,19,4,3,8⟩, ⟨20,20,4,3,2⟩, ⟨23,21,4,3,8⟩, ⟨20,23,4,3,8⟩, ⟨10,25,4,3,4⟩, ⟨63,1,26,15,2⟩]

theorem node37_checked : bitCheck 90 32 bank node37 (65 :: 81 :: 74 :: sites word true) (68 :: 62 :: 72 :: sites word false) = true := by decide +kernel

def node39 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,4,3,1⟩, ⟨56,7,4,3,1⟩, ⟨67,7,4,3,1⟩, ⟨43,10,4,3,1⟩, ⟨52,11,4,3,1⟩, ⟨39,12,4,3,1⟩, ⟨10,13,4,3,1⟩, ⟨5,15,4,3,1⟩, ⟨10,15,4,3,1⟩, ⟨20,17,4,3,1⟩, ⟨23,17,4,3,1⟩, ⟨25,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨1,19,4,3,1⟩, ⟨25,19,4,3,1⟩, ⟨20,20,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨20,22,4,3,1⟩, ⟨20,23,4,3,1⟩]

theorem node39_checked : bitCheck 90 32 bank node39 (63 :: 81 :: 74 :: sites word true) (65 :: 68 :: 62 :: 72 :: sites word false) = true := by decide +kernel

def node40 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨73,1,4,3,1⟩, ⟨74,1,4,3,2⟩, ⟨74,2,4,3,2⟩, ⟨81,2,4,3,3⟩, ⟨75,3,4,3,2⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨69,4,4,3,1⟩, ⟨73,4,4,3,2⟩, ⟨77,4,4,3,1⟩, ⟨73,5,4,3,2⟩, ⟨67,7,4,3,3⟩, ⟨36,8,4,3,10⟩, ⟨44,10,4,3,3⟩, ⟨42,11,4,3,1⟩, ⟨10,13,4,3,10⟩, ⟨43,13,4,3,6⟩, ⟨25,14,4,3,7⟩, ⟨42,14,4,3,4⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨36,15,4,3,10⟩, ⟨44,15,4,3,9⟩, ⟨20,17,4,3,7⟩, ⟨23,17,4,3,10⟩, ⟨25,17,4,3,1⟩, ⟨36,17,4,3,2⟩, ⟨25,18,4,3,6⟩, ⟨1,19,4,3,10⟩, ⟨23,19,4,3,4⟩, ⟨20,22,4,3,6⟩, ⟨73,1,16,10,1⟩, ⟨69,1,20,12,3⟩]

theorem node40_checked : bitCheck 90 32 bank node40 (81 :: 74 :: sites word true) (63 :: 65 :: 68 :: 62 :: 72 :: sites word false) = true := by decide +kernel

def node38 : Certificate := .split 63 node39 node40

theorem node38_checked : bitCheck 90 32 bank node38 (81 :: 74 :: sites word true) (65 :: 68 :: 62 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node39_checked, node40_checked⟩

def node36 : Certificate := .split 65 node37 node38

theorem node36_checked : bitCheck 90 32 bank node36 (81 :: 74 :: sites word true) (68 :: 62 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node37_checked, node38_checked⟩

def node42 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨63,4,4,3,2⟩, ⟨56,7,4,3,2⟩, ⟨35,8,4,3,2⟩, ⟨36,8,4,3,1⟩, ⟨63,8,4,3,2⟩, ⟨60,9,4,3,2⟩, ⟨43,10,4,3,2⟩, ⟨44,10,4,3,2⟩, ⟨52,11,4,3,3⟩, ⟨10,13,4,3,4⟩, ⟨23,14,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,2⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨39,15,4,3,2⟩, ⟨23,17,4,3,4⟩, ⟨25,17,4,3,2⟩, ⟨1,19,4,3,4⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,4⟩, ⟨23,20,4,3,4⟩, ⟨23,21,4,3,2⟩, ⟨20,22,4,3,2⟩, ⟨20,23,4,3,4⟩, ⟨10,25,4,3,1⟩, ⟨73,1,7,5,2⟩]

theorem node42_checked : bitCheck 90 32 bank node42 (63 :: 74 :: sites word true) (81 :: 68 :: 62 :: 72 :: sites word false) = true := by decide +kernel

def node44 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨74,1,4,3,4⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨66,4,4,3,2⟩, ⟨70,4,4,3,2⟩, ⟨73,5,4,3,6⟩, ⟨64,7,4,3,2⟩, ⟨35,8,4,3,10⟩, ⟨60,9,4,3,6⟩, ⟨44,10,4,3,2⟩, ⟨10,13,4,3,10⟩, ⟨39,13,4,3,10⟩, ⟨43,13,4,3,4⟩, ⟨25,14,4,3,10⟩, ⟨42,14,4,3,6⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨20,17,4,3,8⟩, ⟨23,17,4,3,10⟩, ⟨25,18,4,3,4⟩, ⟨1,19,4,3,10⟩, ⟨23,19,4,3,6⟩, ⟨20,22,4,3,6⟩, ⟨20,23,4,3,8⟩, ⟨10,25,4,3,4⟩, ⟨73,1,7,5,2⟩, ⟨73,1,16,10,2⟩, ⟨74,1,16,10,2⟩]

theorem node44_checked : bitCheck 90 32 bank node44 (78 :: 74 :: sites word true) (63 :: 81 :: 68 :: 62 :: 72 :: sites word false) = true := by decide +kernel

def node45 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨73,1,4,3,7⟩, ⟨85,1,4,3,4⟩, ⟨71,2,4,3,3⟩, ⟨74,3,4,3,7⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨59,5,4,3,5⟩, ⟨69,5,4,3,1⟩, ⟨35,8,4,3,1⟩, ⟨36,8,4,3,7⟩, ⟨44,10,4,3,3⟩, ⟨10,13,4,3,10⟩, ⟨43,13,4,3,4⟩, ⟨23,14,4,3,8⟩, ⟨25,14,4,3,6⟩, ⟨42,14,4,3,6⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨37,15,4,3,3⟩, ⟨20,17,4,3,4⟩, ⟨23,17,4,3,10⟩, ⟨25,17,4,3,3⟩, ⟨36,17,4,3,4⟩, ⟨37,17,4,3,3⟩, ⟨25,18,4,3,8⟩, ⟨1,19,4,3,10⟩, ⟨23,19,4,3,2⟩, ⟨23,21,4,3,2⟩, ⟨20,22,4,3,2⟩, ⟨20,23,4,3,10⟩, ⟨10,25,4,3,3⟩, ⟨82,1,7,5,2⟩]

theorem node45_checked : bitCheck 90 32 bank node45 (74 :: sites word true) (78 :: 63 :: 81 :: 68 :: 62 :: 72 :: sites word false) = true := by decide +kernel

def node43 : Certificate := .split 78 node44 node45

theorem node43_checked : bitCheck 90 32 bank node43 (74 :: sites word true) (63 :: 81 :: 68 :: 62 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node44_checked, node45_checked⟩

def node41 : Certificate := .split 63 node42 node43

theorem node41_checked : bitCheck 90 32 bank node41 (74 :: sites word true) (81 :: 68 :: 62 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node42_checked, node43_checked⟩

def node35 : Certificate := .split 81 node36 node41

theorem node35_checked : bitCheck 90 32 bank node35 (74 :: sites word true) (68 :: 62 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node36_checked, node41_checked⟩

def node27 : Certificate := .split 68 node28 node35

theorem node27_checked : bitCheck 90 32 bank node27 (74 :: sites word true) (62 :: 72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node28_checked, node35_checked⟩

def node17 : Certificate := .split 62 node18 node27

theorem node17_checked : bitCheck 90 32 bank node17 (74 :: sites word true) (72 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node18_checked, node27_checked⟩

def node1 : Certificate := .split 72 node2 node17

theorem node1_checked : bitCheck 90 32 bank node1 (74 :: sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node2_checked, node17_checked⟩

def node49 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨81,1,4,3,4⟩, ⟨75,3,4,3,3⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,7⟩, ⟨53,4,4,3,7⟩, ⟨73,5,4,3,4⟩, ⟨53,6,4,3,10⟩, ⟨57,8,4,3,3⟩, ⟨35,9,4,3,10⟩, ⟨43,10,4,3,3⟩, ⟨42,11,4,3,7⟩, ⟨43,11,4,3,7⟩, ⟨42,12,4,3,3⟩, ⟨53,12,4,3,10⟩, ⟨10,13,4,3,10⟩, ⟨40,13,4,3,7⟩, ⟨23,14,4,3,10⟩, ⟨25,14,4,3,10⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨20,16,4,3,7⟩, ⟨37,16,4,3,10⟩, ⟨40,16,4,3,7⟩, ⟨36,17,4,3,10⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,10⟩, ⟨25,19,4,3,6⟩, ⟨20,20,4,3,7⟩, ⟨23,20,4,3,1⟩, ⟨23,21,4,3,10⟩, ⟨36,4,14,9,3⟩]

theorem node49_checked : bitCheck 90 32 bank node49 (65 :: 53 :: 88 :: sites word true) (74 :: sites word false) = true := by decide +kernel

def node52 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨68,1,4,3,1⟩, ⟨69,1,4,3,1⟩, ⟨70,1,4,3,1⟩, ⟨75,1,4,3,1⟩, ⟨78,1,4,3,1⟩, ⟨71,2,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨66,5,4,3,1⟩, ⟨35,8,4,3,2⟩, ⟨35,9,4,3,2⟩, ⟨43,9,4,3,1⟩, ⟨10,13,4,3,2⟩, ⟨40,13,4,3,1⟩, ⟨44,13,4,3,2⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,2⟩, ⟨5,15,4,3,2⟩, ⟨10,15,4,3,2⟩, ⟨20,16,4,3,1⟩, ⟨20,17,4,3,2⟩, ⟨36,17,4,3,2⟩, ⟨35,18,4,3,2⟩, ⟨1,19,4,3,2⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,2⟩, ⟨20,22,4,3,2⟩, ⟨10,25,4,3,2⟩]

theorem node52_checked : bitCheck 90 32 bank node52 (71 :: 70 :: 53 :: 88 :: sites word true) (65 :: 74 :: sites word false) = true := by decide +kernel

def node53 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨75,1,4,3,3⟩, ⟨75,2,4,3,3⟩, ⟨82,2,4,3,2⟩, ⟨72,3,4,3,4⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨77,4,4,3,5⟩, ⟨70,6,4,3,9⟩, ⟨35,8,4,3,12⟩, ⟨36,8,4,3,1⟩, ⟨53,8,4,3,1⟩, ⟨35,9,4,3,12⟩, ⟨61,9,4,3,9⟩, ⟨43,10,4,3,12⟩, ⟨42,11,4,3,2⟩, ⟨42,12,4,3,5⟩, ⟨10,13,4,3,12⟩, ⟨44,13,4,3,12⟩, ⟨25,14,4,3,12⟩, ⟨40,14,4,3,1⟩, ⟨42,14,4,3,4⟩, ⟨5,15,4,3,12⟩, ⟨10,15,4,3,12⟩, ⟨39,15,4,3,6⟩, ⟨20,16,4,3,11⟩, ⟨37,16,4,3,5⟩, ⟨40,16,4,3,8⟩, ⟨36,17,4,3,12⟩, ⟨1,19,4,3,12⟩, ⟨23,19,4,3,2⟩, ⟨20,20,4,3,10⟩, ⟨20,22,4,3,10⟩, ⟨20,23,4,3,7⟩, ⟨10,25,4,3,2⟩]

theorem node53_checked : bitCheck 90 32 bank node53 (70 :: 53 :: 88 :: sites word true) (71 :: 65 :: 74 :: sites word false) = true := by decide +kernel

def node51 : Certificate := .split 71 node52 node53

theorem node51_checked : bitCheck 90 32 bank node51 (70 :: 53 :: 88 :: sites word true) (65 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node52_checked, node53_checked⟩

def node55 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨71,2,4,3,2⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨71,5,4,3,2⟩, ⟨73,5,4,3,2⟩, ⟨35,8,4,3,4⟩, ⟨53,8,4,3,2⟩, ⟨35,9,4,3,4⟩, ⟨42,11,4,3,2⟩, ⟨10,13,4,3,4⟩, ⟨40,13,4,3,4⟩, ⟨43,13,4,3,1⟩, ⟨25,14,4,3,4⟩, ⟨43,14,4,3,3⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,3⟩, ⟨42,15,4,3,1⟩, ⟨20,16,4,3,2⟩, ⟨37,16,4,3,1⟩, ⟨39,16,4,3,1⟩, ⟨40,16,4,3,3⟩, ⟨20,17,4,3,4⟩, ⟨35,18,4,3,4⟩, ⟨1,19,4,3,4⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨20,20,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨20,22,4,3,2⟩, ⟨36,8,7,5,2⟩]

theorem node55_checked : bitCheck 90 32 bank node55 (71 :: 53 :: 88 :: sites word true) (70 :: 65 :: 74 :: sites word false) = true := by decide +kernel

def node57 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨51,1,4,3,1⟩, ⟨75,1,4,3,1⟩, ⟨51,3,4,3,7⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,9⟩, ⟨76,4,4,3,1⟩, ⟨73,5,4,3,2⟩, ⟨37,7,4,3,10⟩, ⟨35,8,4,3,10⟩, ⟨53,8,4,3,3⟩, ⟨35,9,4,3,10⟩, ⟨43,10,4,3,8⟩, ⟨42,11,4,3,6⟩, ⟨10,13,4,3,10⟩, ⟨43,13,4,3,3⟩, ⟨25,14,4,3,10⟩, ⟨40,14,4,3,1⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨36,15,4,3,3⟩, ⟨42,15,4,3,2⟩, ⟨20,16,4,3,7⟩, ⟨37,16,4,3,4⟩, ⟨40,16,4,3,7⟩, ⟨25,18,4,3,4⟩, ⟨23,19,4,3,3⟩, ⟨23,20,4,3,1⟩, ⟨20,22,4,3,4⟩, ⟨20,23,4,3,6⟩, ⟨36,8,7,5,2⟩, ⟨75,1,14,9,2⟩, ⟨76,1,14,9,4⟩, ⟨36,3,18,11,1⟩]

theorem node57_checked : bitCheck 90 32 bank node57 (51 :: 53 :: 88 :: sites word true) (71 :: 70 :: 65 :: 74 :: sites word false) = true := by decide +kernel

def node58 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨86,1,4,3,2⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨69,4,4,3,2⟩, ⟨73,5,4,3,1⟩, ⟨69,6,4,3,2⟩, ⟨36,7,4,3,10⟩, ⟨36,8,4,3,4⟩, ⟨53,8,4,3,3⟩, ⟨35,9,4,3,10⟩, ⟨43,10,4,3,7⟩, ⟨42,11,4,3,8⟩, ⟨42,12,4,3,2⟩, ⟨10,13,4,3,10⟩, ⟨25,14,4,3,10⟩, ⟨40,14,4,3,4⟩, ⟨10,15,4,3,10⟩, ⟨39,15,4,3,3⟩, ⟨20,16,4,3,6⟩, ⟨40,16,4,3,10⟩, ⟨25,17,4,3,10⟩, ⟨25,18,4,3,4⟩, ⟨1,19,4,3,10⟩, ⟨23,19,4,3,3⟩, ⟨20,20,4,3,2⟩, ⟨23,20,4,3,3⟩, ⟨20,22,4,3,2⟩, ⟨20,23,4,3,8⟩, ⟨10,25,4,3,4⟩, ⟨77,1,12,8,6⟩]

theorem node58_checked : bitCheck 90 32 bank node58 (53 :: 88 :: sites word true) (51 :: 71 :: 70 :: 65 :: 74 :: sites word false) = true := by decide +kernel

def node56 : Certificate := .split 51 node57 node58

theorem node56_checked : bitCheck 90 32 bank node56 (53 :: 88 :: sites word true) (71 :: 70 :: 65 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node57_checked, node58_checked⟩

def node54 : Certificate := .split 71 node55 node56

theorem node54_checked : bitCheck 90 32 bank node54 (53 :: 88 :: sites word true) (70 :: 65 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node55_checked, node56_checked⟩

def node50 : Certificate := .split 70 node51 node54

theorem node50_checked : bitCheck 90 32 bank node50 (53 :: 88 :: sites word true) (65 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node51_checked, node54_checked⟩

def node48 : Certificate := .split 65 node49 node50

theorem node48_checked : bitCheck 90 32 bank node48 (53 :: 88 :: sites word true) (74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node49_checked, node50_checked⟩

def node62 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨51,3,4,3,1⟩, ⟨78,3,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,3⟩, ⟨36,4,7,5,1⟩, ⟨73,4,4,3,2⟩, ⟨76,4,4,3,3⟩, ⟨73,5,4,3,2⟩, ⟨35,7,4,3,4⟩, ⟨37,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨36,8,7,5,1⟩, ⟨57,10,4,3,2⟩, ⟨39,12,4,3,4⟩, ⟨44,12,4,3,1⟩, ⟨43,13,4,3,4⟩, ⟨23,14,4,3,4⟩, ⟨42,14,4,3,4⟩, ⟨43,14,4,3,1⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨20,16,4,3,2⟩, ⟨35,16,4,3,2⟩, ⟨40,16,4,3,4⟩, ⟨20,17,4,3,3⟩, ⟨25,18,4,3,4⟩, ⟨20,22,4,3,4⟩, ⟨20,23,4,3,4⟩, ⟨10,25,4,3,1⟩, ⟨10,26,4,3,4⟩]

theorem node62_checked : bitCheck 90 32 bank node62 (56 :: 51 :: 84 :: 88 :: sites word true) (53 :: 74 :: sites word false) = true := by decide +kernel

def node64 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨78,3,4,3,4⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨73,4,4,3,4⟩, ⟨76,4,4,3,2⟩, ⟨67,5,4,3,2⟩, ⟨66,6,4,3,2⟩, ⟨70,6,4,3,2⟩, ⟨37,7,4,3,10⟩, ⟨63,7,4,3,2⟩, ⟨64,7,4,3,2⟩, ⟨35,8,4,3,10⟩, ⟨39,12,4,3,8⟩, ⟨10,13,4,3,10⟩, ⟨23,14,4,3,10⟩, ⟨43,14,4,3,6⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨39,15,4,3,10⟩, ⟨42,15,4,3,4⟩, ⟨20,16,4,3,10⟩, ⟨35,16,4,3,8⟩, ⟨25,18,4,3,4⟩, ⟨23,19,4,3,6⟩, ⟨20,22,4,3,8⟩, ⟨20,23,4,3,8⟩, ⟨10,25,4,3,10⟩, ⟨10,26,4,3,10⟩, ⟨70,3,7,5,4⟩, ⟨70,1,20,12,2⟩]

theorem node64_checked : bitCheck 90 32 bank node64 (85 :: 51 :: 84 :: 88 :: sites word true) (56 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node65 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨73,2,4,3,1⟩, ⟨82,2,4,3,1⟩, ⟨64,3,4,3,1⟩, ⟨75,3,4,3,3⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨69,4,4,3,1⟩, ⟨76,4,4,3,2⟩, ⟨73,5,4,3,1⟩, ⟨70,6,4,3,1⟩, ⟨37,7,4,3,4⟩, ⟨63,7,4,3,2⟩, ⟨35,8,4,3,4⟩, ⟨36,8,7,5,1⟩, ⟨42,9,4,3,3⟩, ⟨10,13,4,3,4⟩, ⟨23,14,4,3,4⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨42,15,4,3,4⟩, ⟨20,16,4,3,3⟩, ⟨35,16,4,3,3⟩, ⟨20,17,4,3,4⟩, ⟨25,18,4,3,3⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,2⟩, ⟨20,20,4,3,1⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,4⟩, ⟨10,26,4,3,4⟩]

theorem node65_checked : bitCheck 90 32 bank node65 (51 :: 84 :: 88 :: sites word true) (85 :: 56 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node63 : Certificate := .split 85 node64 node65

theorem node63_checked : bitCheck 90 32 bank node63 (51 :: 84 :: 88 :: sites word true) (56 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node64_checked, node65_checked⟩

def node61 : Certificate := .split 56 node62 node63

theorem node61_checked : bitCheck 90 32 bank node61 (51 :: 84 :: 88 :: sites word true) (53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node62_checked, node63_checked⟩

def node68 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨75,3,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,7,5,1⟩, ⟨56,4,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨57,10,4,3,1⟩, ⟨43,13,4,3,1⟩, ⟨42,14,4,3,1⟩, ⟨5,15,4,3,1⟩, ⟨10,15,4,3,1⟩, ⟨43,15,4,3,1⟩, ⟨40,16,4,3,1⟩, ⟨20,17,4,3,1⟩, ⟨25,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨20,20,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨20,23,4,3,1⟩, ⟨10,25,4,3,1⟩, ⟨10,26,4,3,1⟩]

theorem node68_checked : bitCheck 90 32 bank node68 (56 :: 60 :: 84 :: 88 :: sites word true) (51 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node69 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨82,2,4,3,4⟩, ⟨64,3,4,3,1⟩, ⟨75,3,4,3,1⟩, ⟨78,3,4,3,4⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨60,4,4,3,4⟩, ⟨60,5,4,3,4⟩, ⟨67,5,4,3,1⟩, ⟨73,5,4,3,3⟩, ⟨63,7,4,3,2⟩, ⟨36,8,4,3,5⟩, ⟨36,8,7,5,3⟩, ⟨57,10,4,3,2⟩, ⟨10,13,4,3,8⟩, ⟨44,13,4,3,1⟩, ⟨5,15,4,3,8⟩, ⟨10,15,4,3,8⟩, ⟨39,15,4,3,4⟩, ⟨42,15,4,3,2⟩, ⟨20,17,4,3,4⟩, ⟨25,17,4,3,5⟩, ⟨25,18,4,3,5⟩, ⟨1,19,4,3,8⟩, ⟨25,19,4,3,3⟩, ⟨20,20,4,3,8⟩, ⟨23,20,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,8⟩, ⟨10,25,4,3,8⟩, ⟨10,26,4,3,8⟩, ⟨67,1,7,5,1⟩, ⟨57,2,14,9,3⟩]

theorem node69_checked : bitCheck 90 32 bank node69 (60 :: 84 :: 88 :: sites word true) (56 :: 51 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node67 : Certificate := .split 56 node68 node69

theorem node67_checked : bitCheck 90 32 bank node67 (60 :: 84 :: 88 :: sites word true) (51 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node68_checked, node69_checked⟩

def node71 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨63,1,4,3,2⟩, ⟨75,3,4,3,9⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨63,4,4,3,1⟩, ⟨76,4,4,3,4⟩, ⟨63,5,4,3,3⟩, ⟨67,6,4,3,7⟩, ⟨63,7,4,3,8⟩, ⟨64,8,4,3,2⟩, ⟨57,10,4,3,2⟩, ⟨44,12,4,3,1⟩, ⟨10,13,4,3,16⟩, ⟨39,13,4,3,3⟩, ⟨42,14,4,3,8⟩, ⟨43,14,4,3,3⟩, ⟨5,15,4,3,16⟩, ⟨10,15,4,3,16⟩, ⟨39,15,4,3,10⟩, ⟨42,15,4,3,7⟩, ⟨20,16,4,3,13⟩, ⟨40,16,4,3,7⟩, ⟨20,17,4,3,6⟩, ⟨25,17,4,3,12⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,16⟩, ⟨23,19,4,3,9⟩, ⟨25,19,4,3,16⟩, ⟨23,20,4,3,10⟩, ⟨23,21,4,3,4⟩, ⟨20,22,4,3,12⟩, ⟨20,23,4,3,14⟩, ⟨10,26,4,3,16⟩, ⟨63,2,14,9,2⟩, ⟨57,2,16,10,4⟩]

theorem node71_checked : bitCheck 90 32 bank node71 (63 :: 84 :: 88 :: sites word true) (60 :: 51 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node73 : Certificate := .dual 2 [⟨35,1,12,8,2⟩, ⟨64,3,4,3,1⟩, ⟨75,3,4,3,1⟩, ⟨79,3,4,3,1⟩, ⟨35,4,4,3,2⟩, ⟨36,4,4,3,2⟩, ⟨43,9,4,3,1⟩, ⟨10,13,4,3,2⟩, ⟨44,13,4,3,1⟩, ⟨42,14,4,3,2⟩, ⟨5,15,4,3,2⟩, ⟨10,15,4,3,2⟩, ⟨39,15,4,3,1⟩, ⟨42,15,4,3,1⟩, ⟨20,16,4,3,1⟩, ⟨20,17,4,3,1⟩, ⟨25,17,4,3,2⟩, ⟨1,19,4,3,1⟩, ⟨20,19,4,3,1⟩, ⟨23,19,4,3,1⟩, ⟨23,21,4,3,1⟩, ⟨20,23,4,3,1⟩, ⟨10,26,4,3,2⟩, ⟨64,1,26,15,1⟩]

theorem node73_checked : bitCheck 90 32 bank node73 (70 :: 84 :: 88 :: sites word true) (63 :: 60 :: 51 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node74 : Certificate := .dual 40 [⟨35,1,12,8,40⟩, ⟨82,1,4,3,11⟩, ⟨78,2,4,3,10⟩, ⟨75,3,4,3,9⟩, ⟨79,3,4,3,9⟩, ⟨35,4,4,3,40⟩, ⟨36,4,4,3,40⟩, ⟨73,5,4,3,9⟩, ⟨68,7,4,3,6⟩, ⟨57,8,4,3,11⟩, ⟨57,9,4,3,6⟩, ⟨57,10,4,3,21⟩, ⟨44,12,4,3,1⟩, ⟨10,13,4,3,40⟩, ⟨39,13,4,3,9⟩, ⟨43,13,4,3,1⟩, ⟨5,15,4,3,40⟩, ⟨10,15,4,3,40⟩, ⟨39,15,4,3,19⟩, ⟨20,16,4,3,31⟩, ⟨40,16,4,3,38⟩, ⟨20,17,4,3,21⟩, ⟨25,17,4,3,38⟩, ⟨25,18,4,3,11⟩, ⟨1,19,4,3,40⟩, ⟨23,19,4,3,26⟩, ⟨20,22,4,3,38⟩, ⟨20,23,4,3,32⟩, ⟨10,26,4,3,40⟩, ⟨65,2,12,8,15⟩, ⟨57,2,16,10,2⟩, ⟨64,1,26,15,2⟩]

theorem node74_checked : bitCheck 90 32 bank node74 (84 :: 88 :: sites word true) (70 :: 63 :: 60 :: 51 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node72 : Certificate := .split 70 node73 node74

theorem node72_checked : bitCheck 90 32 bank node72 (84 :: 88 :: sites word true) (63 :: 60 :: 51 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node73_checked, node74_checked⟩

def node70 : Certificate := .split 63 node71 node72

theorem node70_checked : bitCheck 90 32 bank node70 (84 :: 88 :: sites word true) (60 :: 51 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node71_checked, node72_checked⟩

def node66 : Certificate := .split 60 node67 node70

theorem node66_checked : bitCheck 90 32 bank node66 (84 :: 88 :: sites word true) (51 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node67_checked, node70_checked⟩

def node60 : Certificate := .split 51 node61 node66

theorem node60_checked : bitCheck 90 32 bank node60 (84 :: 88 :: sites word true) (53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node61_checked, node66_checked⟩

def node78 : Certificate := .dual 1 [⟨35,1,12,8,1⟩, ⟨81,2,4,3,1⟩, ⟨35,4,4,3,1⟩, ⟨36,4,7,5,1⟩, ⟨73,5,4,3,1⟩, ⟨59,6,4,3,1⟩, ⟨35,7,4,3,1⟩, ⟨35,8,7,5,1⟩, ⟨44,12,4,3,1⟩, ⟨43,13,4,3,1⟩, ⟨44,13,4,3,1⟩, ⟨5,15,4,3,1⟩, ⟨10,15,4,3,1⟩, ⟨40,16,4,3,1⟩, ⟨25,17,4,3,1⟩, ⟨25,18,4,3,1⟩, ⟨1,19,4,3,1⟩, ⟨23,20,4,3,1⟩, ⟨20,22,4,3,1⟩, ⟨20,23,4,3,1⟩, ⟨10,26,4,3,1⟩]

theorem node78_checked : bitCheck 90 32 bank node78 (83 :: 56 :: 59 :: 88 :: sites word true) (84 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node80 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨85,1,4,3,1⟩, ⟨64,3,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,1⟩, ⟨36,4,7,5,2⟩, ⟨57,6,4,3,1⟩, ⟨69,6,4,3,1⟩, ⟨35,7,4,3,3⟩, ⟨56,7,4,3,2⟩, ⟨35,8,4,3,3⟩, ⟨57,8,4,3,1⟩, ⟨56,11,4,3,1⟩, ⟨42,12,4,3,1⟩, ⟨44,12,4,3,3⟩, ⟨39,13,4,3,1⟩, ⟨5,15,4,3,3⟩, ⟨10,15,4,3,3⟩, ⟨40,16,4,3,3⟩, ⟨20,17,4,3,2⟩, ⟨25,17,4,3,3⟩, ⟨25,18,4,3,2⟩, ⟨1,19,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨20,22,4,3,2⟩, ⟨20,23,4,3,2⟩, ⟨10,25,4,3,1⟩, ⟨10,26,4,3,3⟩, ⟨57,2,16,10,1⟩]

theorem node80_checked : bitCheck 90 32 bank node80 (63 :: 56 :: 59 :: 88 :: sites word true) (83 :: 84 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node81 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨71,2,4,3,1⟩, ⟨75,2,4,3,1⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨65,5,4,3,1⟩, ⟨69,6,4,3,1⟩, ⟨35,7,4,3,4⟩, ⟨35,8,4,3,4⟩, ⟨57,8,4,3,2⟩, ⟨43,9,4,3,1⟩, ⟨61,9,4,3,2⟩, ⟨57,10,4,3,2⟩, ⟨56,11,4,3,1⟩, ⟨42,12,4,3,1⟩, ⟨44,12,4,3,3⟩, ⟨39,13,4,3,1⟩, ⟨43,13,4,3,3⟩, ⟨5,15,4,3,4⟩, ⟨10,15,4,3,4⟩, ⟨37,15,4,3,1⟩, ⟨20,16,4,3,1⟩, ⟨40,16,4,3,4⟩, ⟨20,17,4,3,3⟩, ⟨25,17,4,3,4⟩, ⟨25,18,4,3,1⟩, ⟨1,19,4,3,4⟩, ⟨20,22,4,3,4⟩, ⟨20,23,4,3,3⟩, ⟨10,25,4,3,4⟩, ⟨10,26,4,3,4⟩]

theorem node81_checked : bitCheck 90 32 bank node81 (56 :: 59 :: 88 :: sites word true) (63 :: 83 :: 84 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node79 : Certificate := .split 63 node80 node81

theorem node79_checked : bitCheck 90 32 bank node79 (56 :: 59 :: 88 :: sites word true) (83 :: 84 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node80_checked, node81_checked⟩

def node77 : Certificate := .split 83 node78 node79

theorem node77_checked : bitCheck 90 32 bank node77 (56 :: 59 :: 88 :: sites word true) (84 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node78_checked, node79_checked⟩

def node82 : Certificate := .dual 240 [⟨35,1,12,8,240⟩, ⟨77,1,4,3,18⟩, ⟨73,2,4,3,6⟩, ⟨64,3,4,3,72⟩, ⟨69,3,4,3,33⟩, ⟨72,3,4,3,78⟩, ⟨35,4,4,3,240⟩, ⟨36,4,4,3,240⟩, ⟨69,4,4,3,48⟩, ⟨54,5,4,3,45⟩, ⟨70,5,4,3,9⟩, ⟨72,5,4,3,24⟩, ⟨35,8,4,3,240⟩, ⟨57,10,4,3,30⟩, ⟨42,12,4,3,69⟩, ⟨10,13,4,3,240⟩, ⟨39,13,4,3,9⟩, ⟨44,13,4,3,126⟩, ⟨5,15,4,3,240⟩, ⟨10,15,4,3,240⟩, ⟨37,15,4,3,24⟩, ⟨42,15,4,3,72⟩, ⟨20,16,4,3,207⟩, ⟨20,17,4,3,126⟩, ⟨25,17,4,3,207⟩, ⟨25,18,4,3,102⟩, ⟨1,19,4,3,240⟩, ⟨23,19,4,3,57⟩, ⟨25,19,4,3,159⟩, ⟨20,20,4,3,123⟩, ⟨23,21,4,3,117⟩, ⟨20,22,4,3,90⟩, ⟨20,23,4,3,138⟩, ⟨10,25,4,3,117⟩, ⟨10,26,4,3,240⟩, ⟨57,2,16,10,12⟩, ⟨59,2,16,10,69⟩, ⟨64,1,26,15,33⟩]

theorem node82_checked : bitCheck 90 32 bank node82 (59 :: 88 :: sites word true) (56 :: 84 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node76 : Certificate := .split 56 node77 node82

theorem node76_checked : bitCheck 90 32 bank node76 (59 :: 88 :: sites word true) (84 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node77_checked, node82_checked⟩

def node84 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨75,2,4,3,4⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨69,4,4,3,1⟩, ⟨73,5,4,3,6⟩, ⟨70,6,4,3,7⟩, ⟨61,7,4,3,1⟩, ⟨68,7,4,3,1⟩, ⟨57,10,4,3,2⟩, ⟨10,13,4,3,8⟩, ⟨43,13,4,3,6⟩, ⟨23,14,4,3,7⟩, ⟨40,14,4,3,2⟩, ⟨43,14,4,3,1⟩, ⟨5,15,4,3,8⟩, ⟨10,15,4,3,8⟩, ⟨36,15,4,3,1⟩, ⟨37,15,4,3,5⟩, ⟨42,15,4,3,5⟩, ⟨20,16,4,3,3⟩, ⟨40,16,4,3,2⟩, ⟨20,17,4,3,6⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,8⟩, ⟨23,19,4,3,5⟩, ⟨25,19,4,3,8⟩, ⟨20,20,4,3,2⟩, ⟨20,22,4,3,7⟩, ⟨20,23,4,3,6⟩, ⟨10,25,4,3,6⟩, ⟨10,26,4,3,8⟩, ⟨64,1,26,15,1⟩]

theorem node84_checked : bitCheck 90 32 bank node84 (82 :: 88 :: sites word true) (59 :: 84 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node86 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨67,1,4,3,8⟩, ⟨75,1,4,3,9⟩, ⟨67,3,4,3,7⟩, ⟨72,3,4,3,4⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨69,4,4,3,6⟩, ⟨63,5,4,3,2⟩, ⟨68,5,4,3,1⟩, ⟨69,6,4,3,2⟩, ⟨57,8,4,3,1⟩, ⟨57,10,4,3,1⟩, ⟨44,12,4,3,16⟩, ⟨10,13,4,3,16⟩, ⟨42,13,4,3,3⟩, ⟨44,13,4,3,1⟩, ⟨23,14,4,3,15⟩, ⟨5,15,4,3,16⟩, ⟨10,15,4,3,13⟩, ⟨42,15,4,3,12⟩, ⟨20,16,4,3,16⟩, ⟨20,17,4,3,16⟩, ⟨25,18,4,3,16⟩, ⟨1,19,4,3,16⟩, ⟨23,20,4,3,14⟩, ⟨20,22,4,3,16⟩, ⟨20,23,4,3,16⟩, ⟨10,25,4,3,16⟩, ⟨10,26,4,3,16⟩, ⟨51,6,7,5,1⟩]

theorem node86_checked : bitCheck 90 32 bank node86 (68 :: 88 :: sites word true) (82 :: 59 :: 84 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node87 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨77,1,4,3,2⟩, ⟨67,3,4,3,6⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨69,4,4,3,2⟩, ⟨70,5,4,3,2⟩, ⟨73,5,4,3,2⟩, ⟨69,6,4,3,2⟩, ⟨36,8,4,3,2⟩, ⟨57,10,4,3,4⟩, ⟨40,12,4,3,2⟩, ⟨10,13,4,3,10⟩, ⟨39,13,4,3,4⟩, ⟨44,13,4,3,2⟩, ⟨23,14,4,3,6⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨40,16,4,3,10⟩, ⟨20,17,4,3,10⟩, ⟨35,17,4,3,2⟩, ⟨25,18,4,3,6⟩, ⟨1,19,4,3,10⟩, ⟨23,19,4,3,4⟩, ⟨23,20,4,3,6⟩, ⟨20,22,4,3,8⟩, ⟨20,23,4,3,10⟩, ⟨10,25,4,3,8⟩, ⟨10,26,4,3,10⟩, ⟨75,1,7,5,2⟩, ⟨51,6,7,5,4⟩]

theorem node87_checked : bitCheck 90 32 bank node87 (88 :: sites word true) (68 :: 82 :: 59 :: 84 :: 53 :: 74 :: sites word false) = true := by decide +kernel

def node85 : Certificate := .split 68 node86 node87

theorem node85_checked : bitCheck 90 32 bank node85 (88 :: sites word true) (82 :: 59 :: 84 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node86_checked, node87_checked⟩

def node83 : Certificate := .split 82 node84 node85

theorem node83_checked : bitCheck 90 32 bank node83 (88 :: sites word true) (59 :: 84 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node84_checked, node85_checked⟩

def node75 : Certificate := .split 59 node76 node83

theorem node75_checked : bitCheck 90 32 bank node75 (88 :: sites word true) (84 :: 53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node76_checked, node83_checked⟩

def node59 : Certificate := .split 84 node60 node75

theorem node59_checked : bitCheck 90 32 bank node59 (88 :: sites word true) (53 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node60_checked, node75_checked⟩

def node47 : Certificate := .split 53 node48 node59

theorem node47_checked : bitCheck 90 32 bank node47 (88 :: sites word true) (74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node48_checked, node59_checked⟩

def node91 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨73,2,4,3,3⟩, ⟨77,2,4,3,2⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨56,4,4,3,5⟩, ⟨60,5,4,3,2⟩, ⟨36,8,4,3,8⟩, ⟨57,8,4,3,1⟩, ⟨65,8,4,3,1⟩, ⟨35,9,4,3,5⟩, ⟨60,9,4,3,2⟩, ⟨56,11,4,3,2⟩, ⟨10,13,4,3,8⟩, ⟨44,13,4,3,2⟩, ⟨23,14,4,3,8⟩, ⟨25,14,4,3,3⟩, ⟨42,14,4,3,1⟩, ⟨5,15,4,3,8⟩, ⟨10,15,4,3,8⟩, ⟨39,15,4,3,3⟩, ⟨42,15,4,3,5⟩, ⟨20,17,4,3,5⟩, ⟨25,17,4,3,5⟩, ⟨25,18,4,3,5⟩, ⟨1,19,4,3,8⟩, ⟨25,19,4,3,5⟩, ⟨20,20,4,3,5⟩, ⟨23,21,4,3,8⟩, ⟨20,23,4,3,5⟩, ⟨10,25,4,3,8⟩, ⟨59,1,26,15,3⟩]

theorem node91_checked : bitCheck 90 32 bank node91 (60 :: 79 :: 65 :: sites word true) (88 :: 74 :: sites word false) = true := by decide +kernel

def node93 : Certificate := .dual 40 [⟨35,1,12,8,40⟩, ⟨62,1,4,3,4⟩, ⟨63,1,4,3,4⟩, ⟨64,1,4,3,9⟩, ⟨78,1,4,3,22⟩, ⟨79,1,4,3,9⟩, ⟨75,2,4,3,22⟩, ⟨79,2,4,3,22⟩, ⟨35,4,4,3,40⟩, ⟨36,4,4,3,40⟩, ⟨54,5,4,3,13⟩, ⟨57,8,4,3,9⟩, ⟨65,8,4,3,13⟩, ⟨35,9,4,3,27⟩, ⟨43,11,4,3,4⟩, ⟨10,13,4,3,40⟩, ⟨39,13,4,3,9⟩, ⟨43,13,4,3,9⟩, ⟨23,14,4,3,40⟩, ⟨25,14,4,3,13⟩, ⟨42,14,4,3,31⟩, ⟨5,15,4,3,40⟩, ⟨10,15,4,3,40⟩, ⟨42,15,4,3,31⟩, ⟨20,16,4,3,31⟩, ⟨20,17,4,3,22⟩, ⟨25,17,4,3,27⟩, ⟨25,18,4,3,40⟩, ⟨1,19,4,3,40⟩, ⟨25,19,4,3,13⟩, ⟨23,21,4,3,40⟩, ⟨20,23,4,3,18⟩, ⟨63,2,14,9,9⟩, ⟨62,1,24,14,9⟩]

theorem node93_checked : bitCheck 90 32 bank node93 (81 :: 79 :: 65 :: sites word true) (60 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node95 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨62,1,4,3,2⟩, ⟨73,2,4,3,6⟩, ⟨78,2,4,3,1⟩, ⟨59,3,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨52,5,4,3,1⟩, ⟨36,7,4,3,2⟩, ⟨43,7,4,3,4⟩, ⟨35,9,4,3,1⟩, ⟨43,11,4,3,1⟩, ⟨44,12,4,3,5⟩, ⟨10,13,4,3,6⟩, ⟨39,13,4,3,5⟩, ⟨43,13,4,3,1⟩, ⟨44,13,4,3,6⟩, ⟨23,14,4,3,6⟩, ⟨25,14,4,3,5⟩, ⟨43,14,4,3,6⟩, ⟨10,15,4,3,6⟩, ⟨39,15,4,3,5⟩, ⟨42,15,4,3,6⟩, ⟨25,17,4,3,5⟩, ⟨25,18,4,3,6⟩, ⟨1,19,4,3,6⟩, ⟨25,19,4,3,4⟩, ⟨23,21,4,3,6⟩, ⟨20,23,4,3,6⟩]

theorem node95_checked : bitCheck 90 32 bank node95 (57 :: 79 :: 65 :: sites word true) (81 :: 60 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node96 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨62,1,4,3,1⟩, ⟨77,1,4,3,2⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨75,4,4,3,3⟩, ⟨72,5,4,3,2⟩, ⟨67,6,4,3,4⟩, ⟨56,8,4,3,2⟩, ⟨35,9,4,3,3⟩, ⟨59,10,4,3,2⟩, ⟨42,11,4,3,1⟩, ⟨44,12,4,3,1⟩, ⟨10,13,4,3,6⟩, ⟨39,13,4,3,2⟩, ⟨23,14,4,3,6⟩, ⟨42,14,4,3,3⟩, ⟨5,15,4,3,6⟩, ⟨10,15,4,3,6⟩, ⟨39,15,4,3,1⟩, ⟨20,16,4,3,4⟩, ⟨37,16,4,3,1⟩, ⟨20,17,4,3,4⟩, ⟨25,17,4,3,4⟩, ⟨36,17,4,3,1⟩, ⟨25,18,4,3,6⟩, ⟨1,19,4,3,6⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,1⟩, ⟨23,21,4,3,6⟩, ⟨20,23,4,3,4⟩, ⟨62,1,24,14,2⟩]

theorem node96_checked : bitCheck 90 32 bank node96 (79 :: 65 :: sites word true) (57 :: 81 :: 60 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node94 : Certificate := .split 57 node95 node96

theorem node94_checked : bitCheck 90 32 bank node94 (79 :: 65 :: sites word true) (81 :: 60 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node95_checked, node96_checked⟩

def node92 : Certificate := .split 81 node93 node94

theorem node92_checked : bitCheck 90 32 bank node92 (79 :: 65 :: sites word true) (60 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node93_checked, node94_checked⟩

def node90 : Certificate := .split 60 node91 node92

theorem node90_checked : bitCheck 90 32 bank node90 (79 :: 65 :: sites word true) (88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node91_checked, node92_checked⟩

def node99 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨56,3,4,3,2⟩, ⟨69,3,4,3,4⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨57,4,4,3,6⟩, ⟨64,4,4,3,2⟩, ⟨57,5,4,3,8⟩, ⟨67,5,4,3,2⟩, ⟨66,6,4,3,4⟩, ⟨36,7,4,3,10⟩, ⟨56,8,4,3,6⟩, ⟨57,8,4,3,10⟩, ⟨57,9,4,3,4⟩, ⟨42,11,4,3,2⟩, ⟨53,12,4,3,8⟩, ⟨10,13,4,3,10⟩, ⟨39,13,4,3,2⟩, ⟨44,13,4,3,8⟩, ⟨23,14,4,3,10⟩, ⟨42,14,4,3,2⟩, ⟨10,15,4,3,10⟩, ⟨42,15,4,3,10⟩, ⟨20,16,4,3,8⟩, ⟨20,17,4,3,10⟩, ⟨25,17,4,3,8⟩, ⟨1,19,4,3,10⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,8⟩, ⟨23,20,4,3,2⟩, ⟨23,21,4,3,10⟩, ⟨20,23,4,3,2⟩, ⟨10,25,4,3,10⟩]

theorem node99_checked : bitCheck 90 32 bank node99 (57 :: 72 :: 65 :: sites word true) (79 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node101 : Certificate := .dual 40 [⟨35,1,12,8,40⟩, ⟨64,1,4,3,2⟩, ⟨82,1,4,3,2⟩, ⟨59,3,4,3,6⟩, ⟨35,4,4,3,40⟩, ⟨36,4,4,3,40⟩, ⟨60,4,4,3,8⟩, ⟨61,4,4,3,12⟩, ⟨62,5,4,3,8⟩, ⟨67,5,4,3,2⟩, ⟨68,5,4,3,4⟩, ⟨72,5,4,3,24⟩, ⟨66,6,4,3,10⟩, ⟨56,8,4,3,6⟩, ⟨65,8,4,3,18⟩, ⟨42,10,4,3,20⟩, ⟨42,11,4,3,18⟩, ⟨10,13,4,3,40⟩, ⟨39,13,4,3,4⟩, ⟨23,14,4,3,40⟩, ⟨25,14,4,3,22⟩, ⟨42,14,4,3,34⟩, ⟨5,15,4,3,40⟩, ⟨10,15,4,3,40⟩, ⟨39,15,4,3,6⟩, ⟨20,16,4,3,16⟩, ⟨20,17,4,3,34⟩, ⟨25,17,4,3,34⟩, ⟨1,19,4,3,40⟩, ⟨23,19,4,3,28⟩, ⟨25,19,4,3,6⟩, ⟨23,20,4,3,28⟩, ⟨23,21,4,3,40⟩, ⟨20,23,4,3,22⟩, ⟨10,25,4,3,32⟩, ⟨69,3,7,5,16⟩, ⟨62,1,24,14,6⟩]

theorem node101_checked : bitCheck 90 32 bank node101 (84 :: 72 :: 65 :: sites word true) (57 :: 79 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node102 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨56,3,4,3,3⟩, ⟨64,3,4,3,3⟩, ⟨69,3,4,3,1⟩, ⟨72,3,4,3,6⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨61,4,4,3,1⟩, ⟨65,4,4,3,1⟩, ⟨72,5,4,3,5⟩, ⟨65,6,4,3,1⟩, ⟨56,8,4,3,3⟩, ⟨65,8,4,3,2⟩, ⟨35,9,4,3,3⟩, ⟨42,10,4,3,2⟩, ⟨43,11,4,3,2⟩, ⟨10,13,4,3,8⟩, ⟨43,13,4,3,3⟩, ⟨23,14,4,3,8⟩, ⟨25,14,4,3,3⟩, ⟨5,15,4,3,8⟩, ⟨10,15,4,3,8⟩, ⟨20,16,4,3,6⟩, ⟨20,17,4,3,6⟩, ⟨25,17,4,3,5⟩, ⟨36,17,4,3,3⟩, ⟨1,19,4,3,8⟩, ⟨23,19,4,3,5⟩, ⟨23,20,4,3,7⟩, ⟨23,21,4,3,8⟩, ⟨20,23,4,3,6⟩, ⟨10,25,4,3,8⟩, ⟨64,1,7,5,1⟩, ⟨61,1,18,11,1⟩]

theorem node102_checked : bitCheck 90 32 bank node102 (72 :: 65 :: sites word true) (84 :: 57 :: 79 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node100 : Certificate := .split 84 node101 node102

theorem node100_checked : bitCheck 90 32 bank node100 (72 :: 65 :: sites word true) (57 :: 79 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node101_checked, node102_checked⟩

def node98 : Certificate := .split 57 node99 node100

theorem node98_checked : bitCheck 90 32 bank node98 (72 :: 65 :: sites word true) (79 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node99_checked, node100_checked⟩

def node104 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨75,1,4,3,5⟩, ⟨62,3,4,3,4⟩, ⟨67,3,4,3,1⟩, ⟨78,3,4,3,1⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨65,4,4,3,1⟩, ⟨64,6,4,3,2⟩, ⟨69,6,4,3,1⟩, ⟨62,7,4,3,1⟩, ⟨57,8,4,3,4⟩, ⟨35,9,4,3,1⟩, ⟨43,11,4,3,2⟩, ⟨54,11,4,3,4⟩, ⟨40,12,4,3,4⟩, ⟨10,13,4,3,6⟩, ⟨43,13,4,3,3⟩, ⟨23,14,4,3,6⟩, ⟨25,14,4,3,5⟩, ⟨42,14,4,3,3⟩, ⟨43,14,4,3,2⟩, ⟨5,15,4,3,6⟩, ⟨10,15,4,3,6⟩, ⟨25,17,4,3,6⟩, ⟨1,19,4,3,6⟩, ⟨23,19,4,3,6⟩, ⟨25,19,4,3,1⟩, ⟨23,20,4,3,5⟩, ⟨23,21,4,3,6⟩, ⟨20,23,4,3,6⟩, ⟨10,25,4,3,4⟩, ⟨36,8,7,5,2⟩]

theorem node104_checked : bitCheck 90 32 bank node104 (76 :: 65 :: sites word true) (72 :: 79 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node105 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨64,1,4,3,2⟩, ⟨56,3,4,3,2⟩, ⟨59,3,4,3,3⟩, ⟨78,3,4,3,3⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨65,4,4,3,4⟩, ⟨69,6,4,3,1⟩, ⟨59,8,4,3,1⟩, ⟨65,8,4,3,2⟩, ⟨35,9,4,3,1⟩, ⟨57,10,4,3,2⟩, ⟨42,11,4,3,4⟩, ⟨10,13,4,3,6⟩, ⟨39,13,4,3,3⟩, ⟨43,13,4,3,1⟩, ⟨44,13,4,3,4⟩, ⟨23,14,4,3,6⟩, ⟨25,14,4,3,1⟩, ⟨42,14,4,3,2⟩, ⟨5,15,4,3,6⟩, ⟨10,15,4,3,6⟩, ⟨20,16,4,3,3⟩, ⟨20,17,4,3,6⟩, ⟨1,19,4,3,6⟩, ⟨23,19,4,3,6⟩, ⟨25,19,4,3,5⟩, ⟨23,20,4,3,1⟩, ⟨23,21,4,3,6⟩, ⟨20,23,4,3,4⟩, ⟨10,25,4,3,6⟩]

theorem node105_checked : bitCheck 90 32 bank node105 (65 :: sites word true) (76 :: 72 :: 79 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node103 : Certificate := .split 76 node104 node105

theorem node103_checked : bitCheck 90 32 bank node103 (65 :: sites word true) (72 :: 79 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node104_checked, node105_checked⟩

def node97 : Certificate := .split 72 node98 node103

theorem node97_checked : bitCheck 90 32 bank node97 (65 :: sites word true) (79 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node98_checked, node103_checked⟩

def node89 : Certificate := .split 79 node90 node97

theorem node89_checked : bitCheck 90 32 bank node89 (65 :: sites word true) (88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node90_checked, node97_checked⟩

def node109 : Certificate := .dual 10 [⟨35,1,12,8,10⟩, ⟨81,1,4,3,3⟩, ⟨67,2,4,3,6⟩, ⟨71,2,4,3,4⟩, ⟨78,3,4,3,3⟩, ⟨35,4,4,3,10⟩, ⟨36,4,4,3,10⟩, ⟨59,4,4,3,3⟩, ⟨72,5,4,3,3⟩, ⟨66,6,4,3,3⟩, ⟨71,6,4,3,3⟩, ⟨35,8,4,3,10⟩, ⟨59,8,4,3,1⟩, ⟨35,9,4,3,10⟩, ⟨10,13,4,3,10⟩, ⟨42,14,4,3,10⟩, ⟨43,14,4,3,10⟩, ⟨5,15,4,3,10⟩, ⟨10,15,4,3,10⟩, ⟨20,16,4,3,10⟩, ⟨20,17,4,3,10⟩, ⟨25,17,4,3,10⟩, ⟨25,18,4,3,10⟩, ⟨1,19,4,3,10⟩, ⟨25,19,4,3,4⟩, ⟨20,20,4,3,10⟩, ⟨23,20,4,3,3⟩, ⟨20,22,4,3,10⟩, ⟨20,23,4,3,7⟩, ⟨69,3,7,5,4⟩]

theorem node109_checked : bitCheck 90 32 bank node109 (84 :: 71 :: 59 :: sites word true) (65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node110 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨69,1,4,3,2⟩, ⟨70,1,4,3,3⟩, ⟨71,2,4,3,2⟩, ⟨72,3,4,3,3⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,24⟩, ⟨59,4,4,3,23⟩, ⟨56,5,4,3,2⟩, ⟨71,6,4,3,2⟩, ⟨57,7,4,3,7⟩, ⟨64,7,4,3,3⟩, ⟨35,8,4,3,24⟩, ⟨62,8,4,3,9⟩, ⟨35,9,4,3,15⟩, ⟨10,13,4,3,24⟩, ⟨43,13,4,3,22⟩, ⟨44,13,4,3,1⟩, ⟨25,14,4,3,1⟩, ⟨43,14,4,3,1⟩, ⟨5,15,4,3,24⟩, ⟨10,15,4,3,24⟩, ⟨42,15,4,3,15⟩, ⟨20,16,4,3,24⟩, ⟨20,17,4,3,24⟩, ⟨25,17,4,3,24⟩, ⟨36,17,4,3,9⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,24⟩, ⟨23,19,4,3,19⟩, ⟨20,20,4,3,3⟩, ⟨23,20,4,3,1⟩, ⟨20,22,4,3,15⟩, ⟨20,23,4,3,22⟩, ⟨10,25,4,3,21⟩, ⟨77,1,7,5,2⟩, ⟨71,2,7,5,19⟩]

theorem node110_checked : bitCheck 90 32 bank node110 (71 :: 59 :: sites word true) (84 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node108 : Certificate := .split 84 node109 node110

theorem node108_checked : bitCheck 90 32 bank node108 (71 :: 59 :: sites word true) (65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node109_checked, node110_checked⟩

def node113 : Certificate := .dual 12 [⟨35,1,12,8,12⟩, ⟨73,2,4,3,3⟩, ⟨72,3,4,3,8⟩, ⟨77,3,4,3,1⟩, ⟨80,3,4,3,3⟩, ⟨35,4,4,3,12⟩, ⟨36,4,4,3,12⟩, ⟨59,7,4,3,3⟩, ⟨35,8,4,3,12⟩, ⟨62,8,4,3,4⟩, ⟨54,9,4,3,3⟩, ⟨59,9,4,3,7⟩, ⟨42,10,4,3,8⟩, ⟨10,13,4,3,7⟩, ⟨43,13,4,3,4⟩, ⟨25,14,4,3,12⟩, ⟨40,14,4,3,5⟩, ⟨42,14,4,3,8⟩, ⟨44,14,4,3,12⟩, ⟨5,15,4,3,12⟩, ⟨10,15,4,3,12⟩, ⟨39,15,4,3,4⟩, ⟨42,15,4,3,12⟩, ⟨25,17,4,3,12⟩, ⟨35,17,4,3,4⟩, ⟨25,18,4,3,8⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,3⟩, ⟨20,20,4,3,1⟩, ⟨23,20,4,3,7⟩, ⟨20,22,4,3,12⟩, ⟨20,23,4,3,9⟩, ⟨1,24,4,3,5⟩, ⟨10,25,4,3,11⟩, ⟨73,2,7,5,1⟩]

theorem node113_checked : bitCheck 90 32 bank node113 (86 :: 72 :: 59 :: sites word true) (71 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node114 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨73,2,4,3,1⟩, ⟨72,3,4,3,4⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨73,4,4,3,1⟩, ⟨54,5,4,3,6⟩, ⟨67,5,4,3,3⟩, ⟨68,5,4,3,2⟩, ⟨67,6,4,3,1⟩, ⟨35,8,4,3,6⟩, ⟨35,9,4,3,4⟩, ⟨42,10,4,3,2⟩, ⟨10,13,4,3,6⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,6⟩, ⟨5,15,4,3,6⟩, ⟨10,15,4,3,6⟩, ⟨42,15,4,3,6⟩, ⟨20,16,4,3,4⟩, ⟨25,17,4,3,6⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,6⟩, ⟨23,19,4,3,3⟩, ⟨25,19,4,3,3⟩, ⟨20,20,4,3,3⟩, ⟨23,20,4,3,3⟩, ⟨20,23,4,3,6⟩, ⟨10,25,4,3,3⟩, ⟨73,2,7,5,1⟩]

theorem node114_checked : bitCheck 90 32 bank node114 (72 :: 59 :: sites word true) (86 :: 71 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node112 : Certificate := .split 86 node113 node114

theorem node112_checked : bitCheck 90 32 bank node112 (72 :: 59 :: sites word true) (71 :: 65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node113_checked, node114_checked⟩

def node116 : Certificate := .dual 3 [⟨35,1,12,8,3⟩, ⟨73,2,4,3,1⟩, ⟨35,4,4,3,3⟩, ⟨36,4,4,3,3⟩, ⟨69,4,4,3,2⟩, ⟨70,5,4,3,1⟩, ⟨69,6,4,3,1⟩, ⟨35,8,4,3,3⟩, ⟨54,8,4,3,3⟩, ⟨10,13,4,3,3⟩, ⟨44,13,4,3,3⟩, ⟨25,14,4,3,2⟩, ⟨42,14,4,3,3⟩, ⟨5,15,4,3,3⟩, ⟨10,15,4,3,3⟩, ⟨20,16,4,3,3⟩, ⟨25,17,4,3,3⟩, ⟨36,17,4,3,1⟩, ⟨25,18,4,3,2⟩, ⟨1,19,4,3,3⟩, ⟨23,19,4,3,1⟩, ⟨25,19,4,3,3⟩, ⟨20,20,4,3,1⟩, ⟨20,22,4,3,3⟩, ⟨20,23,4,3,3⟩, ⟨10,25,4,3,2⟩]

theorem node116_checked : bitCheck 90 32 bank node116 (70 :: 59 :: sites word true) (72 :: 71 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node117 : Certificate := .dual 8 [⟨35,1,12,8,8⟩, ⟨54,1,4,3,1⟩, ⟨56,1,4,3,2⟩, ⟨73,2,4,3,1⟩, ⟨78,3,4,3,3⟩, ⟨35,4,4,3,8⟩, ⟨36,4,4,3,8⟩, ⟨69,6,4,3,1⟩, ⟨36,7,4,3,1⟩, ⟨35,8,4,3,8⟩, ⟨59,8,4,3,2⟩, ⟨35,9,4,3,8⟩, ⟨57,10,4,3,3⟩, ⟨56,11,4,3,2⟩, ⟨42,12,4,3,2⟩, ⟨10,13,4,3,5⟩, ⟨43,13,4,3,2⟩, ⟨5,15,4,3,7⟩, ⟨10,15,4,3,7⟩, ⟨39,15,4,3,5⟩, ⟨20,16,4,3,8⟩, ⟨25,17,4,3,8⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,6⟩, ⟨23,19,4,3,5⟩, ⟨25,19,4,3,6⟩, ⟨20,20,4,3,3⟩, ⟨23,20,4,3,2⟩, ⟨20,22,4,3,8⟩, ⟨20,23,4,3,6⟩, ⟨1,24,4,3,3⟩, ⟨10,25,4,3,5⟩, ⟨73,2,7,5,3⟩]

theorem node117_checked : bitCheck 90 32 bank node117 (59 :: sites word true) (70 :: 72 :: 71 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node115 : Certificate := .split 70 node116 node117

theorem node115_checked : bitCheck 90 32 bank node115 (59 :: sites word true) (72 :: 71 :: 65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node116_checked, node117_checked⟩

def node111 : Certificate := .split 72 node112 node115

theorem node111_checked : bitCheck 90 32 bank node111 (59 :: sites word true) (71 :: 65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node112_checked, node115_checked⟩

def node107 : Certificate := .split 71 node108 node111

theorem node107_checked : bitCheck 90 32 bank node107 (59 :: sites word true) (65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node108_checked, node111_checked⟩

def node120 : Certificate := .dual 24 [⟨35,1,12,8,24⟩, ⟨75,1,4,3,2⟩, ⟨81,1,4,3,18⟩, ⟨82,1,4,3,2⟩, ⟨78,2,4,3,16⟩, ⟨75,3,4,3,2⟩, ⟨35,4,4,3,24⟩, ⟨36,4,4,3,24⟩, ⟨72,5,4,3,18⟩, ⟨68,7,4,3,6⟩, ⟨36,8,7,5,18⟩, ⟨35,9,4,3,3⟩, ⟨42,9,4,3,3⟩, ⟨57,9,4,3,6⟩, ⟨40,11,4,3,21⟩, ⟨42,11,4,3,3⟩, ⟨10,13,4,3,24⟩, ⟨43,13,4,3,3⟩, ⟨25,14,4,3,18⟩, ⟨42,14,4,3,21⟩, ⟨43,14,4,3,15⟩, ⟨5,15,4,3,24⟩, ⟨10,15,4,3,24⟩, ⟨37,15,4,3,6⟩, ⟨39,15,4,3,18⟩, ⟨42,15,4,3,3⟩, ⟨20,17,4,3,6⟩, ⟨25,18,4,3,20⟩, ⟨1,19,4,3,24⟩, ⟨23,19,4,3,4⟩, ⟨25,19,4,3,24⟩, ⟨20,22,4,3,20⟩, ⟨20,23,4,3,18⟩, ⟨10,25,4,3,3⟩, ⟨75,1,12,8,1⟩, ⟨70,1,18,11,3⟩]

theorem node120_checked : bitCheck 90 32 bank node120 (82 :: 84 :: sites word true) (59 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node122 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨75,1,4,3,1⟩, ⟨76,1,4,3,4⟩, ⟨75,3,4,3,9⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨72,4,4,3,3⟩, ⟨77,4,4,3,4⟩, ⟨71,6,4,3,2⟩, ⟨63,7,4,3,2⟩, ⟨36,8,7,5,8⟩, ⟨35,9,7,5,3⟩, ⟨40,11,4,3,13⟩, ⟨56,11,4,3,2⟩, ⟨39,12,4,3,3⟩, ⟨10,13,4,3,16⟩, ⟨25,14,4,3,11⟩, ⟨42,14,4,3,14⟩, ⟨43,14,4,3,3⟩, ⟨5,15,4,3,16⟩, ⟨10,15,4,3,16⟩, ⟨39,15,4,3,13⟩, ⟨42,15,4,3,13⟩, ⟨20,16,4,3,8⟩, ⟨20,17,4,3,3⟩, ⟨25,18,4,3,9⟩, ⟨35,18,4,3,2⟩, ⟨1,19,4,3,16⟩, ⟨23,19,4,3,7⟩, ⟨20,20,4,3,2⟩, ⟨23,20,4,3,11⟩, ⟨20,22,4,3,16⟩, ⟨20,23,4,3,16⟩, ⟨10,25,4,3,6⟩, ⟨67,2,12,8,3⟩]

theorem node122_checked : bitCheck 90 32 bank node122 (89 :: 84 :: sites word true) (82 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node123 : Certificate := .dual 6 [⟨35,1,12,8,6⟩, ⟨75,1,4,3,1⟩, ⟨76,1,4,3,1⟩, ⟨71,2,4,3,1⟩, ⟨78,3,4,3,3⟩, ⟨35,4,4,3,6⟩, ⟨36,4,4,3,6⟩, ⟨72,4,4,3,3⟩, ⟨66,6,4,3,1⟩, ⟨36,8,7,5,1⟩, ⟨35,9,4,3,3⟩, ⟨57,9,4,3,2⟩, ⟨57,10,4,3,1⟩, ⟨40,11,4,3,3⟩, ⟨10,13,4,3,6⟩, ⟨25,14,4,3,3⟩, ⟨42,14,4,3,6⟩, ⟨43,14,4,3,1⟩, ⟨5,15,4,3,6⟩, ⟨10,15,4,3,6⟩, ⟨36,15,4,3,3⟩, ⟨39,15,4,3,4⟩, ⟨42,15,4,3,2⟩, ⟨20,16,4,3,5⟩, ⟨20,17,4,3,2⟩, ⟨25,18,4,3,3⟩, ⟨1,19,4,3,6⟩, ⟨23,19,4,3,3⟩, ⟨23,20,4,3,6⟩, ⟨20,22,4,3,6⟩, ⟨10,25,4,3,5⟩, ⟨67,2,7,5,2⟩]

theorem node123_checked : bitCheck 90 32 bank node123 (84 :: sites word true) (89 :: 82 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node121 : Certificate := .split 89 node122 node123

theorem node121_checked : bitCheck 90 32 bank node121 (84 :: sites word true) (82 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node122_checked, node123_checked⟩

def node119 : Certificate := .split 82 node120 node121

theorem node119_checked : bitCheck 90 32 bank node119 (84 :: sites word true) (59 :: 65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node120_checked, node121_checked⟩

def node126 : Certificate := .dual 4 [⟨35,1,12,8,4⟩, ⟨75,2,4,3,2⟩, ⟨35,4,4,3,4⟩, ⟨36,4,4,3,4⟩, ⟨39,5,4,3,4⟩, ⟨52,5,4,3,2⟩, ⟨62,5,4,3,1⟩, ⟨44,6,4,3,2⟩, ⟨69,6,4,3,2⟩, ⟨62,7,4,3,2⟩, ⟨54,8,4,3,4⟩, ⟨35,9,4,3,4⟩, ⟨42,10,4,3,2⟩, ⟨57,10,4,3,1⟩, ⟨40,11,4,3,4⟩, ⟨44,12,4,3,2⟩, ⟨40,14,4,3,2⟩, ⟨5,15,4,3,2⟩, ⟨10,15,4,3,4⟩, ⟨42,15,4,3,1⟩, ⟨20,17,4,3,4⟩, ⟨25,18,4,3,2⟩, ⟨1,19,4,3,4⟩, ⟨23,19,4,3,2⟩, ⟨25,19,4,3,2⟩, ⟨23,20,4,3,2⟩, ⟨20,22,4,3,4⟩, ⟨20,23,4,3,4⟩, ⟨10,25,4,3,4⟩]

theorem node126_checked : bitCheck 90 32 bank node126 (62 :: 54 :: sites word true) (84 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node127 : Certificate := .dual 240 [⟨35,1,12,8,240⟩, ⟨51,1,4,3,48⟩, ⟨75,1,4,3,93⟩, ⟨70,3,4,3,125⟩, ⟨72,3,4,3,22⟩, ⟨35,4,4,3,240⟩, ⟨36,4,4,3,189⟩, ⟨73,4,4,3,115⟩, ⟨77,4,4,3,10⟩, ⟨39,5,4,3,240⟩, ⟨36,8,4,3,3⟩, ⟨54,9,4,3,10⟩, ⟨56,11,4,3,51⟩, ⟨39,12,4,3,51⟩, ⟨43,13,4,3,189⟩, ⟨44,13,4,3,32⟩, ⟨25,14,4,3,109⟩, ⟨40,14,4,3,51⟩, ⟨5,15,4,3,240⟩, ⟨10,15,4,3,240⟩, ⟨36,15,4,3,10⟩, ⟨42,15,4,3,157⟩, ⟨20,16,4,3,189⟩, ⟨35,16,4,3,80⟩, ⟨20,17,4,3,240⟩, ⟨36,17,4,3,83⟩, ⟨25,18,4,3,93⟩, ⟨1,19,4,3,240⟩, ⟨23,19,4,3,147⟩, ⟨20,20,4,3,70⟩, ⟨23,20,4,3,128⟩, ⟨20,22,4,3,240⟩, ⟨20,23,4,3,179⟩, ⟨10,25,4,3,115⟩, ⟨75,1,7,5,22⟩, ⟨36,3,16,10,51⟩]

theorem node127_checked : bitCheck 90 32 bank node127 (54 :: sites word true) (62 :: 84 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node125 : Certificate := .split 62 node126 node127

theorem node125_checked : bitCheck 90 32 bank node125 (54 :: sites word true) (84 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node126_checked, node127_checked⟩

def node129 : Certificate := .dual 40 [⟨35,1,12,8,40⟩, ⟨75,1,4,3,7⟩, ⟨75,2,4,3,2⟩, ⟨64,3,4,3,9⟩, ⟨72,3,4,3,1⟩, ⟨35,4,4,3,40⟩, ⟨36,4,4,3,28⟩, ⟨77,4,4,3,3⟩, ⟨64,6,4,3,3⟩, ⟨69,6,4,3,7⟩, ⟨56,7,4,3,11⟩, ⟨57,7,4,3,22⟩, ⟨64,7,4,3,1⟩, ⟨35,9,4,3,25⟩, ⟨40,11,4,3,15⟩, ⟨42,11,4,3,7⟩, ⟨40,12,4,3,9⟩, ⟨10,13,4,3,40⟩, ⟨43,13,4,3,17⟩, ⟨5,15,4,3,40⟩, ⟨10,15,4,3,40⟩, ⟨36,15,4,3,11⟩, ⟨42,15,4,3,18⟩, ⟨20,16,4,3,19⟩, ⟨35,16,4,3,15⟩, ⟨36,17,4,3,8⟩, ⟨25,18,4,3,21⟩, ⟨1,19,4,3,40⟩, ⟨23,19,4,3,19⟩, ⟨25,19,4,3,11⟩, ⟨23,20,4,3,18⟩, ⟨20,22,4,3,40⟩, ⟨20,23,4,3,29⟩, ⟨10,25,4,3,28⟩, ⟨67,2,12,8,8⟩, ⟨36,4,12,8,12⟩, ⟨67,1,16,10,9⟩]

theorem node129_checked : bitCheck 90 32 bank node129 (64 :: sites word true) (54 :: 84 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node130 : Certificate := .dual 16 [⟨35,1,12,8,16⟩, ⟨75,1,4,3,5⟩, ⟨71,2,4,3,1⟩, ⟨72,3,4,3,1⟩, ⟨35,4,4,3,16⟩, ⟨36,4,4,3,16⟩, ⟨77,4,4,3,1⟩, ⟨71,5,4,3,7⟩, ⟨56,7,4,3,4⟩, ⟨36,8,4,3,3⟩, ⟨62,8,4,3,5⟩, ⟨40,11,4,3,10⟩, ⟨39,12,4,3,3⟩, ⟨10,13,4,3,16⟩, ⟨43,13,4,3,12⟩, ⟨44,13,4,3,2⟩, ⟨25,14,4,3,15⟩, ⟨43,14,4,3,3⟩, ⟨5,15,4,3,16⟩, ⟨10,15,4,3,16⟩, ⟨36,15,4,3,2⟩, ⟨42,15,4,3,11⟩, ⟨20,16,4,3,13⟩, ⟨25,18,4,3,11⟩, ⟨1,19,4,3,16⟩, ⟨23,19,4,3,5⟩, ⟨20,20,4,3,6⟩, ⟨23,20,4,3,9⟩, ⟨20,23,4,3,14⟩, ⟨10,25,4,3,7⟩, ⟨35,9,7,5,1⟩, ⟨67,2,12,8,1⟩, ⟨70,1,18,11,1⟩, ⟨68,1,20,12,3⟩]

theorem node130_checked : bitCheck 90 32 bank node130 (sites word true) (64 :: 54 :: 84 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by decide +kernel

def node128 : Certificate := .split 64 node129 node130

theorem node128_checked : bitCheck 90 32 bank node128 (sites word true) (54 :: 84 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node129_checked, node130_checked⟩

def node124 : Certificate := .split 54 node125 node128

theorem node124_checked : bitCheck 90 32 bank node124 (sites word true) (84 :: 59 :: 65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node125_checked, node128_checked⟩

def node118 : Certificate := .split 84 node119 node124

theorem node118_checked : bitCheck 90 32 bank node118 (sites word true) (59 :: 65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node119_checked, node124_checked⟩

def node106 : Certificate := .split 59 node107 node118

theorem node106_checked : bitCheck 90 32 bank node106 (sites word true) (65 :: 88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node107_checked, node118_checked⟩

def node88 : Certificate := .split 65 node89 node106

theorem node88_checked : bitCheck 90 32 bank node88 (sites word true) (88 :: 74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node89_checked, node106_checked⟩

def node46 : Certificate := .split 88 node47 node88

theorem node46_checked : bitCheck 90 32 bank node46 (sites word true) (74 :: sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node47_checked, node88_checked⟩

def node0 : Certificate := .split 74 node1 node46

theorem node0_checked : bitCheck 90 32 bank node0 (sites word true) (sites word false) = true := by
  change (_ && _) = true
  exact Bool.and_eq_true.mpr ⟨node1_checked, node46_checked⟩

theorem right_upper {s : Nat → Bool} (free : Free s 90) (known : Known s word) :
    count s 45 45 ≤ 18 :=
  right_of_verified_cover (word := word) (weight := 14) (goal := 18) (proof := node0)
    (by decide +kernel) node0_checked free known

end OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.H2Pattern571
set_option pp.width 1000
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.H2Pattern571.node0_checked
#print axioms OMA.Erdos142P23.FourTermInterval.Portable23.CoreBounds.H2Pattern571.right_upper
