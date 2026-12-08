import ShallowDiagonal
namespace PentominoShallowDiagonal

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked192 : row 192=true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checked193 : row 193=true := by decide +kernel

end PentominoShallowDiagonal
