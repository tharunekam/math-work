/- SPDX-License-Identifier: Apache-2.0 -/
import W19SixTableCheck
namespace W19SixTablePart0
open W19SixTableAnalysis W19PhysicalRecordTable

def rows : List Table := [[[1],[1],[1],[1],[1],[1]],
  [[1,1],[1],[1],[1],[1]],
  [[1],[1,1],[1],[1],[1]],
  [[1,1,1],[1],[1],[1]],
  [[1],[1],[1,1],[1],[1]],
  [[1,1],[1,1],[1],[1]],
  [[1],[1,1,1],[1],[1]],
  [[1,1,1,1],[1],[1]],
  [[1],[1],[1],[1,1],[1]],
  [[1,1],[1],[1,1],[1]],
  [[1],[1,1],[1,1],[1]],
  [[1,1,1],[1,1],[1]],
  [[1],[1],[1,1,1],[1]],
  [[1,1],[1,1,1],[1]],
  [[1],[1,1,1,1],[1]],
  [[1,1,1,1,1],[1]],
  [[1],[1],[1],[1],[1,1]],
  [[1,1],[1],[1],[1,1]],
  [[1],[1,1],[1],[1,1]],
  [[1,1,1],[1],[1,1]],
  [[1],[1],[1,1],[1,1]],
  [[1,1],[1,1],[1,1]],
  [[1],[1,1,1],[1,1]],
  [[1,1,1,1],[1,1]],
  [[1],[1],[1],[1,1,1]],
  [[1,1],[1],[1,1,1]],
  [[1],[1,1],[1,1,1]]]

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem row0 : rowOK [[1],[1],[1],[1],[1],[1]]=true := rfl
private theorem row1 : rowOK [[1,1],[1],[1],[1],[1]]=true := rfl
private theorem row2 : rowOK [[1],[1,1],[1],[1],[1]]=true := rfl
private theorem row3 : rowOK [[1,1,1],[1],[1],[1]]=true := rfl
private theorem row4 : rowOK [[1],[1],[1,1],[1],[1]]=true := rfl
private theorem row5 : rowOK [[1,1],[1,1],[1],[1]]=true := rfl
private theorem row6 : rowOK [[1],[1,1,1],[1],[1]]=true := rfl
private theorem row7 : rowOK [[1,1,1,1],[1],[1]]=true := rfl
private theorem row8 : rowOK [[1],[1],[1],[1,1],[1]]=true := rfl
private theorem row9 : rowOK [[1,1],[1],[1,1],[1]]=true := rfl
private theorem row10 : rowOK [[1],[1,1],[1,1],[1]]=true := rfl
private theorem row11 : rowOK [[1,1,1],[1,1],[1]]=true := rfl
private theorem row12 : rowOK [[1],[1],[1,1,1],[1]]=true := rfl
private theorem row13 : rowOK [[1,1],[1,1,1],[1]]=true := rfl
private theorem row14 : rowOK [[1],[1,1,1,1],[1]]=true := rfl
private theorem row15 : rowOK [[1,1,1,1,1],[1]]=true := rfl
private theorem row16 : rowOK [[1],[1],[1],[1],[1,1]]=true := rfl
private theorem row17 : rowOK [[1,1],[1],[1],[1,1]]=true := rfl
private theorem row18 : rowOK [[1],[1,1],[1],[1,1]]=true := rfl
private theorem row19 : rowOK [[1,1,1],[1],[1,1]]=true := rfl
private theorem row20 : rowOK [[1],[1],[1,1],[1,1]]=true := rfl
private theorem row21 : rowOK [[1,1],[1,1],[1,1]]=true := rfl
private theorem row22 : rowOK [[1],[1,1,1],[1,1]]=true := rfl
private theorem row23 : rowOK [[1,1,1,1],[1,1]]=true := rfl
private theorem row24 : rowOK [[1],[1],[1],[1,1,1]]=true := rfl
private theorem row25 : rowOK [[1,1],[1],[1,1,1]]=true := rfl
private theorem row26 : rowOK [[1],[1,1],[1,1,1]]=true := rfl

theorem coverage : rows.all rowOK=true := by
  simp only [rows,List.all_cons,List.all_nil,Bool.true_and,
    row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26]
end W19SixTablePart0
