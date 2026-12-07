import RegularCoreSieve

namespace Erdos132.RegularCoreSieve

/-- Cosine coefficients use the power basis of 2 cos(π/13); the split reduction uses a primitive 26-th root 840 modulo 20021. -/
def data13 : Data where
  order := 13
  prime := 20021
  root := 840
  polynomial := [-1,-3,6,4,-5,-1,1]
  center := true
  missing := none
  cosines := #[⟨2, [2,0,0,0,0,0]⟩,
    ⟨4153, [0,1,0,0,0,0]⟩,
    ⟨9326, [-2,0,1,0,0,0]⟩,
    ⟨6111, [0,-3,0,1,0,0]⟩,
    ⟨3050, [2,0,-4,0,1,0]⟩,
    ⟨7267, [0,5,0,-5,0,1]⟩,
    ⟨5154, [-1,3,3,-4,-1,1]⟩,
    ⟨14867, [1,-3,-3,4,1,-1]⟩,
    ⟨12754, [0,-5,0,5,0,-1]⟩,
    ⟨16971, [-2,0,4,0,-1,0]⟩,
    ⟨13910, [0,3,0,-1,0,0]⟩,
    ⟨10695, [2,0,-1,0,0,0]⟩,
    ⟨15868, [0,-1,0,0,0,0]⟩,
    ⟨20019, [-2,0,0,0,0,0]⟩]
  palette := [⟨10697, [4,0,-1,0,0,0]⟩,
    ⟨16973, [0,0,4,0,-1,0]⟩,
    ⟨14869, [3,-3,-3,4,1,-1]⟩,
    ⟨7269, [2,5,0,-5,0,1]⟩,
    ⟨6113, [2,-3,0,1,0,0]⟩,
    ⟨4155, [2,1,0,0,0,0]⟩,
    ⟨1, [1,0,0,0,0,0]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem data_13_checked : dataOK data13 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_0 : axisOK data13 0 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_1 : axisOK data13 1 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_2 : axisOK data13 2 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_3 : axisOK data13 3 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_4 : axisOK data13 4 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_5 : axisOK data13 5 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_6 : axisOK data13 6 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_7 : axisOK data13 7 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_8 : axisOK data13 8 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_9 : axisOK data13 9 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_10 : axisOK data13 10 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_11 : axisOK data13 11 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem axis_13_12 : axisOK data13 12 = true := by decide

#print axioms axis_13_0
#print axioms axis_13_12

end Erdos132.RegularCoreSieve
