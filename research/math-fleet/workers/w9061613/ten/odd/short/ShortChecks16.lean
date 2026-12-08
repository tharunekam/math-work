import ShortRows
namespace PentominoShallowDiagonal
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem short_192 : shortRow 192=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem short_193 : shortRow 193=true := by decide +kernel

end PentominoShallowDiagonal
