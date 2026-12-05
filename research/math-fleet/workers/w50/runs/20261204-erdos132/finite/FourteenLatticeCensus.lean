import SevenLengthCensusCore

namespace Erdos132.SmallSevenLengthModels
open Erdos132.TriangularModels
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def m14_0 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (2, 0)]
private theorem m14_0_checked : checked 14 21 m14_0 = true := by decide

def m14_1 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, 0), (0, 2)]
private theorem m14_1_checked : checked 14 21 m14_1 = true := by decide

def m14_2 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, 0), (2, -2)]
private theorem m14_2_checked : checked 14 21 m14_2 = true := by decide

def m14_3 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, 0), (-2, 2)]
private theorem m14_3_checked : checked 14 21 m14_3 = true := by decide

def m14_4 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, 0), (0, -2)]
private theorem m14_4_checked : checked 14 21 m14_4 = true := by decide

def m14_5 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, -2), (0, -2)]
private theorem m14_5_checked : checked 14 21 m14_5 = true := by decide

def m14_6 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, -2), (-2, 0)]
private theorem m14_6_checked : checked 14 21 m14_6 = true := by decide

def m14_7 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (0, -2), (-2, 0)]
private theorem m14_7_checked : checked 14 21 m14_7 = true := by decide

def m14_8 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (2, 0), (0, 2), (2, -2)]
private theorem m14_8_checked : checked 14 21 m14_8 = true := by decide

def m14_9 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (2, 0), (0, 2), (-2, 2)]
private theorem m14_9_checked : checked 14 21 m14_9 = true := by decide

def m14_10 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (2, 0), (0, 2), (3, -1)]
private theorem m14_10_checked : checked 14 21 m14_10 = true := by decide

def m14_11 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (2, 0), (-2, 2), (0, -2)]
private theorem m14_11_checked : checked 14 21 m14_11 = true := by decide

def m14_12 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (2, 0), (-2, 2), (2, 1)]
private theorem m14_12_checked : checked 14 21 m14_12 = true := by decide

def m14_13 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (2, 0), (2, 1), (3, -1)]
private theorem m14_13_checked : checked 14 21 m14_13 = true := by decide

def m14_14 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (0, 2), (2, -2), (-2, 0)]
private theorem m14_14_checked : checked 14 21 m14_14 = true := by decide

def m14_15 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (0, 2), (2, -2), (2, 1)]
private theorem m14_15_checked : checked 14 21 m14_15 = true := by decide

def m14_16 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (0, 2), (-2, 2), (-2, 0)]
private theorem m14_16_checked : checked 14 21 m14_16 = true := by decide

def m14_17 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (0, 2), (-2, 2), (2, 1)]
private theorem m14_17_checked : checked 14 21 m14_17 = true := by decide

def m14_18 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (0, 2), (2, 1), (3, -1)]
private theorem m14_18_checked : checked 14 21 m14_18 = true := by decide

def m14_19 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 2), (0, -2), (-2, 0)]
private theorem m14_19_checked : checked 14 21 m14_19 = true := by decide

def m14_20 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (-1, -1), (2, 0), (2, -2), (0, -2)]
private theorem m14_20_checked : checked 14 21 m14_20 = true := by decide

def m14_21 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (-1, -1), (2, 0), (-2, 2), (0, -2)]
private theorem m14_21_checked : checked 14 21 m14_21 = true := by decide

def m14_22 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (-1, -1), (2, -2), (0, -2), (-2, 0)]
private theorem m14_22_checked : checked 14 21 m14_22 = true := by decide

def m14_23 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (2, 0), (-2, 2), (2, 1), (1, 2)]
private theorem m14_23_checked : checked 14 21 m14_23 = true := by decide

def m14_24 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (2, 0), (-2, 2), (2, 1), (-1, 3)]
private theorem m14_24_checked : checked 14 21 m14_24 = true := by decide

def m14_25 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (2, 0), (-2, 2), (1, 2), (-1, 3)]
private theorem m14_25_checked : checked 14 21 m14_25 = true := by decide

def m14_26 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (2, 0), (2, 1), (3, -1), (1, 2)]
private theorem m14_26_checked : checked 14 21 m14_26 = true := by decide

def m14_27 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (2, 0), (2, 1), (1, 2), (-1, 3)]
private theorem m14_27_checked : checked 14 21 m14_27 = true := by decide

def m14_28 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (2, -2), (2, 1), (3, -1), (1, 2)]
private theorem m14_28_checked : checked 14 21 m14_28 = true := by decide

def m14_29 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-2, 1), (-1, -1), (2, 0), (-2, 2), (0, -2)]
private theorem m14_29_checked : checked 14 21 m14_29 = true := by decide

def m14_30 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-2, 1), (2, 0), (-2, 2), (1, 2), (-1, 3)]
private theorem m14_30_checked : checked 14 21 m14_30 = true := by decide

def m14_31 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-2, 1), (0, 2), (-2, 2), (-2, 0), (-1, 3)]
private theorem m14_31_checked : checked 14 21 m14_31 = true := by decide

def m14_32 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-2, 1), (0, 2), (-2, 2), (1, 2), (-1, 3)]
private theorem m14_32_checked : checked 14 21 m14_32 = true := by decide

def m14_33 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (0, 2), (2, -2), (2, 1), (3, -1), (1, 2)]
private theorem m14_33_checked : checked 14 21 m14_33 = true := by decide

def m14_34 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (0, 2), (2, -2), (2, 1), (1, 2), (3, -2)]
private theorem m14_34_checked : checked 14 21 m14_34 = true := by decide

def m14_35 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (0, 2), (-2, 2), (2, 1), (1, 2), (-1, 3)]
private theorem m14_35_checked : checked 14 21 m14_35 = true := by decide

def m14_36 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (0, 2), (2, 1), (3, -1), (1, 2), (3, -2)]
private theorem m14_36_checked : checked 14 21 m14_36 = true := by decide

def m14_37 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (1, -2), (2, 0), (0, 2), (2, -2), (2, 1), (3, -1)]
private theorem m14_37_checked : checked 14 21 m14_37 = true := by decide

def m14_38 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (1, -2), (2, 0), (0, 2), (2, -2), (2, 1), (3, -2)]
private theorem m14_38_checked : checked 14 21 m14_38 = true := by decide

def m14_39 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (1, -2), (2, 0), (0, 2), (2, -2), (3, -1), (3, -2)]
private theorem m14_39_checked : checked 14 21 m14_39 = true := by decide

def m14_40 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (1, -2), (2, 0), (0, 2), (2, 1), (3, -1), (3, -2)]
private theorem m14_40_checked : checked 14 21 m14_40 = true := by decide

def m14_41 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (1, -2), (2, 0), (2, -2), (2, 1), (3, -1), (3, -2)]
private theorem m14_41_checked : checked 14 21 m14_41 = true := by decide

def m14_42 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (1, -2), (2, 0), (0, -2), (3, -1), (3, -2), (2, -3)]
private theorem m14_42_checked : checked 14 21 m14_42 = true := by decide

def m14_43 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (-1, -1), (2, 0), (2, -2), (0, -2), (3, -2), (2, -3)]
private theorem m14_43_checked : checked 14 21 m14_43 = true := by decide

def m14_44 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, 0), (0, 2), (2, -2), (2, 1), (3, -1), (1, 2)]
private theorem m14_44_checked : checked 14 21 m14_44 = true := by decide

def m14_45 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, 0), (0, 2), (2, -2), (2, 1), (3, -1), (3, -2)]
private theorem m14_45_checked : checked 14 21 m14_45 = true := by decide

def m14_46 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, 0), (0, 2), (2, -2), (2, 1), (1, 2), (3, -2)]
private theorem m14_46_checked : checked 14 21 m14_46 = true := by decide

def m14_47 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, 0), (0, 2), (2, -2), (3, -1), (1, 2), (3, -2)]
private theorem m14_47_checked : checked 14 21 m14_47 = true := by decide

def m14_48 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, 0), (2, -2), (0, -2), (3, -1), (3, -2), (2, -3)]
private theorem m14_48_checked : checked 14 21 m14_48 = true := by decide

def m14_49 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, 0), (2, -2), (2, 1), (3, -1), (1, 2), (3, -2)]
private theorem m14_49_checked : checked 14 21 m14_49 = true := by decide

def m14_50 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, 0), (-2, 2), (2, 1), (1, 2), (-1, 3), (-2, 3)]
private theorem m14_50_checked : checked 14 21 m14_50 = true := by decide

def m14_51 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (2, 0), (0, 2), (2, -2), (2, 1), (3, -1), (1, 2), (3, -2)]
private theorem m14_51_checked : checked 14 21 m14_51 = true := by decide

def m14_52 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (-2, 2), (0, -2)]
private theorem m14_52_checked : checked 14 21 m14_52 = true := by decide

def m14_53 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (-2, 2), (-2, 0)]
private theorem m14_53_checked : checked 14 21 m14_53 = true := by decide

def m14_54 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (-2, 2), (0, -2), (-2, 0)]
private theorem m14_54_checked : checked 14 21 m14_54 = true := by decide

def m14_55 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (2, -1), (-1, 2), (-2, 1), (-1, -1), (2, -2), (0, -2), (-2, 0)]
private theorem m14_55_checked : checked 14 21 m14_55 = true := by decide

def m14_56 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (2, -1), (-1, 2), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0)]
private theorem m14_56_checked : checked 14 21 m14_56 = true := by decide

def m14_57 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (2, 0), (2, -2), (0, -2)]
private theorem m14_57_checked : checked 14 21 m14_57 = true := by decide

def m14_58 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (2, 0), (-2, 2), (0, -2)]
private theorem m14_58_checked : checked 14 21 m14_58 = true := by decide

def m14_59 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (2, -2), (0, -2), (-2, 0)]
private theorem m14_59_checked : checked 14 21 m14_59 = true := by decide

def m14_60 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0)]
private theorem m14_60_checked : checked 14 21 m14_60 = true := by decide

def m14_61 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (-1, 2), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0), (-3, 2)]
private theorem m14_61_checked : checked 14 21 m14_61 = true := by decide

def m14_62 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (1, -2), (0, 2), (2, -2), (2, 1), (3, -1), (3, -2), (3, 0)]
private theorem m14_62_checked : checked 14 21 m14_62 = true := by decide

def m14_63 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (-2, 1), (-1, -1), (0, 2), (-2, 2), (-2, 0), (-2, 3), (-3, 2)]
private theorem m14_63_checked : checked 14 21 m14_63 = true := by decide

def m14_64 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0), (-3, 1)]
private theorem m14_64_checked : checked 14 21 m14_64 = true := by decide

def m14_65 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-3, 1), (-2, -1)]
private theorem m14_65_checked : checked 14 21 m14_65 = true := by decide

def m14_66 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (-2, 2), (-2, 0), (-3, 1), (-2, -1)]
private theorem m14_66_checked : checked 14 21 m14_66 = true := by decide

def m14_67 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (1, -2), (-2, 1), (-2, 2), (0, -2), (-2, 0), (-3, 1), (-2, -1)]
private theorem m14_67_checked : checked 14 21 m14_67 = true := by decide

def m14_68 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (1, -2), (2, 0), (0, 2), (2, -2), (2, 1), (3, -1), (3, 0)]
private theorem m14_68_checked : checked 14 21 m14_68 = true := by decide

def m14_69 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (-2, 1), (-1, -1), (0, 2), (-2, 0), (-2, 3), (-3, 2), (-3, 1)]
private theorem m14_69_checked : checked 14 21 m14_69 = true := by decide

def m14_70 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0), (-3, 1), (-2, -1)]
private theorem m14_70_checked : checked 14 21 m14_70 = true := by decide

def m14_71 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (-2, 1), (-1, -1), (0, -2), (-2, 0), (-3, 2), (-3, 1), (-2, -1)]
private theorem m14_71_checked : checked 14 21 m14_71 = true := by decide

def m14_72 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (-1, -1), (-2, 2), (0, -2), (-2, 0), (-3, 2), (-3, 1), (-2, -1)]
private theorem m14_72_checked : checked 14 21 m14_72 = true := by decide

def m14_73 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-2, 1), (-1, -1), (0, 2), (-2, 2), (-2, 0), (-2, 3), (-3, 2), (-3, 1)]
private theorem m14_73_checked : checked 14 21 m14_73 = true := by decide

def m14_74 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0), (-3, 2), (-1, -2), (-3, 1)]
private theorem m14_74_checked : checked 14 21 m14_74 = true := by decide

def m14_75 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0), (-3, 2), (-3, 1), (-2, -1)]
private theorem m14_75_checked : checked 14 21 m14_75 = true := by decide

def m14_76 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-3, 2), (-1, -2), (-3, 1), (-2, -1)]
private theorem m14_76_checked : checked 14 21 m14_76 = true := by decide

def m14_77 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-2, 1), (0, 2), (-2, 2), (-2, 0), (-1, 3), (-2, 3), (-3, 2), (-3, 1)]
private theorem m14_77_checked : checked 14 21 m14_77 = true := by decide

def m14_78 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-2, 1), (-2, 2), (0, -2), (-2, 0), (-3, 2), (-1, -2), (-3, 1), (-2, -1)]
private theorem m14_78_checked : checked 14 21 m14_78 = true := by decide

def m14_79 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (2, 0), (0, 2), (2, -2), (2, 1), (3, -1), (1, 2), (3, -2), (3, 0)]
private theorem m14_79_checked : checked 14 21 m14_79 = true := by decide

def m14_80 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (1, -2), (-2, 1), (-1, -1), (2, -2), (0, -2), (-2, 0), (1, -3), (-1, -2), (-2, -1)]
private theorem m14_80_checked : checked 14 21 m14_80 = true := by decide

def catalogue14 : List (List Point) := [m14_0, m14_1, m14_2, m14_3, m14_4, m14_5, m14_6, m14_7, m14_8, m14_9, m14_10, m14_11, m14_12, m14_13, m14_14, m14_15, m14_16, m14_17, m14_18, m14_19, m14_20, m14_21, m14_22, m14_23, m14_24, m14_25, m14_26, m14_27, m14_28, m14_29, m14_30, m14_31, m14_32, m14_33, m14_34, m14_35, m14_36, m14_37, m14_38, m14_39, m14_40, m14_41, m14_42, m14_43, m14_44, m14_45, m14_46, m14_47, m14_48, m14_49, m14_50, m14_51, m14_52, m14_53, m14_54, m14_55, m14_56, m14_57, m14_58, m14_59, m14_60, m14_61, m14_62, m14_63, m14_64, m14_65, m14_66, m14_67, m14_68, m14_69, m14_70, m14_71, m14_72, m14_73, m14_74, m14_75, m14_76, m14_77, m14_78, m14_79, m14_80]

theorem facts14 (ps : List Point) (member : ps ∈ catalogue14) : Counts 14 21 ps := by
  have result : catalogue14.all (checked 14 21) = true := by
    exact carry m14_0_checked (carry m14_1_checked (carry m14_2_checked (carry m14_3_checked (carry m14_4_checked (carry m14_5_checked (carry m14_6_checked (carry m14_7_checked (carry m14_8_checked (carry m14_9_checked (carry m14_10_checked (carry m14_11_checked (carry m14_12_checked (carry m14_13_checked (carry m14_14_checked (carry m14_15_checked (carry m14_16_checked (carry m14_17_checked (carry m14_18_checked (carry m14_19_checked (carry m14_20_checked (carry m14_21_checked (carry m14_22_checked (carry m14_23_checked (carry m14_24_checked (carry m14_25_checked (carry m14_26_checked (carry m14_27_checked (carry m14_28_checked (carry m14_29_checked (carry m14_30_checked (carry m14_31_checked (carry m14_32_checked (carry m14_33_checked (carry m14_34_checked (carry m14_35_checked (carry m14_36_checked (carry m14_37_checked (carry m14_38_checked (carry m14_39_checked (carry m14_40_checked (carry m14_41_checked (carry m14_42_checked (carry m14_43_checked (carry m14_44_checked (carry m14_45_checked (carry m14_46_checked (carry m14_47_checked (carry m14_48_checked (carry m14_49_checked (carry m14_50_checked (carry m14_51_checked (carry m14_52_checked (carry m14_53_checked (carry m14_54_checked (carry m14_55_checked (carry m14_56_checked (carry m14_57_checked (carry m14_58_checked (carry m14_59_checked (carry m14_60_checked (carry m14_61_checked (carry m14_62_checked (carry m14_63_checked (carry m14_64_checked (carry m14_65_checked (carry m14_66_checked (carry m14_67_checked (carry m14_68_checked (carry m14_69_checked (carry m14_70_checked (carry m14_71_checked (carry m14_72_checked (carry m14_73_checked (carry m14_74_checked (carry m14_75_checked (carry m14_76_checked (carry m14_77_checked (carry m14_78_checked (carry m14_79_checked (carry m14_80_checked (rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact of_decide_eq_true (List.all_eq_true.mp result ps member)

end Erdos132.SmallSevenLengthModels
#print axioms Erdos132.SmallSevenLengthModels.facts14
