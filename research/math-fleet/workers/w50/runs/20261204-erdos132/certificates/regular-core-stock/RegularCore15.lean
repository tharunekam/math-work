import RegularCoreSieve

namespace Erdos132.RegularCoreSieve

/-- Cosine coefficients use the power basis of 2 cos(π/15); the split reduction uses a primitive 30-th root 4828 modulo 20011. -/
def data15 : Data where
  order := 15
  prime := 20011
  root := 4828
  polynomial := [1,-4,-4,1,1]
  center := false
  missing := some 0
  cosines := #[⟨2, [2,0,0,0]⟩,
    ⟨6059, [0,1,0,0]⟩,
    ⟨11305, [-2,0,1,0]⟩,
    ⟨13294, [0,-3,0,1]⟩,
    ⟨12777, [1,4,0,-1]⟩,
    ⟨1, [1,0,0,0]⟩,
    ⟨13293, [-1,-3,0,1]⟩,
    ⟨18022, [-2,3,1,-1]⟩,
    ⟨1989, [2,-3,-1,1]⟩,
    ⟨6718, [1,3,0,-1]⟩,
    ⟨20010, [-1,0,0,0]⟩,
    ⟨7234, [-1,-4,0,1]⟩,
    ⟨6717, [0,3,0,-1]⟩,
    ⟨8706, [2,0,-1,0]⟩,
    ⟨13952, [0,-1,0,0]⟩,
    ⟨20009, [-2,0,0,0]⟩]
  palette := [⟨8708, [4,0,-1,0]⟩,
    ⟨7236, [1,-4,0,1]⟩,
    ⟨6720, [3,3,0,-1]⟩,
    ⟨18024, [0,3,1,-1]⟩,
    ⟨3, [3,0,0,0]⟩,
    ⟨13296, [2,-3,0,1]⟩,
    ⟨6061, [2,1,0,0]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem data_15_checked : dataOK data15 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_0 : axisOK data15 0 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_1 : axisOK data15 1 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_2 : axisOK data15 2 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_3 : axisOK data15 3 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_4 : axisOK data15 4 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_5 : axisOK data15 5 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_6 : axisOK data15 6 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_7 : axisOK data15 7 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_8 : axisOK data15 8 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_9 : axisOK data15 9 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_10 : axisOK data15 10 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_11 : axisOK data15 11 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_12 : axisOK data15 12 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_13 : axisOK data15 13 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_15_14 : axisOK data15 14 = true := by decide

#print axioms axis_15_0
#print axioms axis_15_14

end Erdos132.RegularCoreSieve
