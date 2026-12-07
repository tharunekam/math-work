import RegularCoreSieve

namespace Erdos132.RegularCoreSieve

/-- Cosine coefficients use the power basis of 2 cos(π/14); the split reduction uses a primitive 28-th root 17944 modulo 20021. -/
def data14 : Data where
  order := 14
  prime := 20021
  root := 17944
  polynomial := [-7,0,14,0,-7,0,1]
  center := false
  missing := none
  cosines := #[⟨2, [2,0,0,0,0,0]⟩,
    ⟨6049, [0,1,0,0,0,0]⟩,
    ⟨12032, [-2,0,1,0,0,0]⟩,
    ⟨19205, [0,-3,0,1,0,0]⟩,
    ⟨17192, [2,0,-4,0,1,0]⟩,
    ⟨6150, [0,5,0,-5,0,1]⟩,
    ⟨5161, [5,0,-5,0,1,0]⟩,
    ⟨0, [0,0,0,0,0,0]⟩,
    ⟨14860, [-5,0,5,0,-1,0]⟩,
    ⟨13871, [0,-5,0,5,0,-1]⟩,
    ⟨2829, [-2,0,4,0,-1,0]⟩,
    ⟨816, [0,3,0,-1,0,0]⟩,
    ⟨7989, [2,0,-1,0,0,0]⟩,
    ⟨13972, [0,-1,0,0,0,0]⟩,
    ⟨20019, [-2,0,0,0,0,0]⟩]
  palette := [⟨7991, [4,0,-1,0,0,0]⟩,
    ⟨2831, [0,0,4,0,-1,0]⟩,
    ⟨14862, [-3,0,5,0,-1,0]⟩,
    ⟨5163, [7,0,-5,0,1,0]⟩,
    ⟨17194, [4,0,-4,0,1,0]⟩,
    ⟨12034, [0,0,1,0,0,0]⟩,
    ⟨4, [4,0,0,0,0,0]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem data_14_checked : dataOK data14 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_0 : axisOK data14 0 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_1 : axisOK data14 1 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_2 : axisOK data14 2 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_3 : axisOK data14 3 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_4 : axisOK data14 4 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_5 : axisOK data14 5 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_6 : axisOK data14 6 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_7 : axisOK data14 7 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_8 : axisOK data14 8 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_9 : axisOK data14 9 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_10 : axisOK data14 10 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_11 : axisOK data14 11 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_12 : axisOK data14 12 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_14_13 : axisOK data14 13 = true := by decide

#print axioms axis_14_0
#print axioms axis_14_13

end Erdos132.RegularCoreSieve
