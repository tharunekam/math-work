import SevenLengthCensusCore

namespace Erdos132.SmallSevenLengthModels
open Erdos132.TriangularModels
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def m15_0 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (2, 0), (0, 2)]
private theorem m15_0_checked : checked 15 27 m15_0 = true := by decide

def m15_1 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (2, 0), (-2, 2)]
private theorem m15_1_checked : checked 15 27 m15_1 = true := by decide

def m15_2 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, 0), (0, 2), (2, -2)]
private theorem m15_2_checked : checked 15 27 m15_2 = true := by decide

def m15_3 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, 0), (2, -2), (0, -2)]
private theorem m15_3_checked : checked 15 27 m15_3 = true := by decide

def m15_4 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, 0), (-2, 2), (0, -2)]
private theorem m15_4_checked : checked 15 27 m15_4 = true := by decide

def m15_5 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (2, -2), (0, -2), (-2, 0)]
private theorem m15_5_checked : checked 15 27 m15_5 = true := by decide

def m15_6 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (2, 0), (0, 2), (-2, 2), (2, 1)]
private theorem m15_6_checked : checked 15 27 m15_6 = true := by decide

def m15_7 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (1, -2), (0, 2), (2, -2), (2, 1), (3, -1)]
private theorem m15_7_checked : checked 15 27 m15_7 = true := by decide

def m15_8 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (-1, 2), (2, 0), (-2, 2), (2, 1), (1, 2), (-1, 3)]
private theorem m15_8_checked : checked 15 27 m15_8 = true := by decide

def m15_9 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, -1), (0, 2), (2, -2), (2, 1), (3, -1), (1, 2), (3, -2)]
private theorem m15_9_checked : checked 15 27 m15_9 = true := by decide

def m15_10 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (1, -2), (2, 0), (0, 2), (2, -2), (2, 1), (3, -1), (3, -2)]
private theorem m15_10_checked : checked 15 27 m15_10 = true := by decide

def m15_11 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0), (1, 1), (2, 0), (0, 2), (2, -2), (2, 1), (3, -1), (1, 2), (3, -2)]
private theorem m15_11_checked : checked 15 27 m15_11 = true := by decide

def m15_12 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (1, 1), (2, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0)]
private theorem m15_12_checked : checked 15 27 m15_12 = true := by decide

def m15_13 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 2), (1, -2), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0), (-3, 1), (-2, -1)]
private theorem m15_13_checked : checked 15 27 m15_13 = true := by decide

def m15_14 : List Point := [(0, 0), (1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-2, 1), (-1, -1), (-2, 2), (0, -2), (-2, 0), (-3, 2), (-1, -2), (-3, 1), (-2, -1)]
private theorem m15_14_checked : checked 15 27 m15_14 = true := by decide

def catalogue15 : List (List Point) := [m15_0, m15_1, m15_2, m15_3, m15_4, m15_5, m15_6, m15_7, m15_8, m15_9, m15_10, m15_11, m15_12, m15_13, m15_14]

theorem facts15 (ps : List Point) (member : ps ∈ catalogue15) : Counts 15 27 ps := by
  have result : catalogue15.all (checked 15 27) = true := by
    exact carry m15_0_checked (carry m15_1_checked (carry m15_2_checked (carry m15_3_checked (carry m15_4_checked (carry m15_5_checked (carry m15_6_checked (carry m15_7_checked (carry m15_8_checked (carry m15_9_checked (carry m15_10_checked (carry m15_11_checked (carry m15_12_checked (carry m15_13_checked (carry m15_14_checked (rfl)))))))))))))))
  exact of_decide_eq_true (List.all_eq_true.mp result ps member)

end Erdos132.SmallSevenLengthModels
#print axioms Erdos132.SmallSevenLengthModels.facts15
