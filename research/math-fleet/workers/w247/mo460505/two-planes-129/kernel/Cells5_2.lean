prelude
import Masks5
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G5
def r38 : List (List Nat) := unpack 36 0x1d42701d40751d3c691d3a671d38521d376b1d364b1d35391d32571d31491d30651d2f3f1d2a331d26531d25471d245d1d234f1d204d1d1f3b1c7b7f1c6f7d1c69831c65821c5b6e1c55601c54811c53711c52611c51621c4d781c4c6c1c4b7e1c4a771c49751c475d1c4564
theorem ok38 : Good r38 m38 m39 36 := by
  constructor <;> decide +kernel
def r39 : List (List Nat) := unpack 36 0x1e39671e37521e36681e354c1e325a1e31581e30761e2f661e272c1e267e1e25541e24601e235e1e212e1e206a1e1f4e1d7e841d78811d767c1d6e6f1d6a741d68721d667b1d63771d60801d5e7f1d5c821d5a7a1d58791d54831d505f1d4e731d4c711d4a591d487d1d456d
theorem ok39 : Good r39 m39 m40 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G5
