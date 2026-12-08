import NinePairData
namespace PentominoNinePairTable

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row0 : (List.range 81).all (good 0)=true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row1 : (List.range 81).all (good 1)=true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row2 : (List.range 81).all (good 2)=true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row3 : (List.range 81).all (good 3)=true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row4 : (List.range 81).all (good 4)=true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row5 : (List.range 81).all (good 5)=true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row6 : (List.range 81).all (good 6)=true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row7 : (List.range 81).all (good 7)=true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem row8 : (List.range 81).all (good 8)=true := by decide +kernel

end PentominoNinePairTable
