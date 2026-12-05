prelude
import Masks6
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G6
def r42 : List (List Nat) := unpack 36 0x1d3e791d3c531d3a771d386b1d37521d366f1d35591d303d1d2f391d26451d25411d244d1d233b1d20611d1f5b1c797f1c71811c676d1c657d1c5f741c5a5e1c597e1c56641c556e1c51781c4f6a1c4e761c4d801c4b7c1c495b1c45571c42771c416f1c406c1c3f821c3e48
theorem ok42 : Good r42 m42 m43 36 := by
  constructor <;> decide +kernel
def r43 : List (List Nat) := unpack 36 0x1e39771e38521e367b1e35601e30781e2f3e1e29341e272c1e26801e25461e24541e234e1e212e1e20721e1f621d80821d787a1d727e1d707c1d6e751d696d1d66731d627d1d5f7b1d5c711d5a601d58831d55571d54641d4e631d4c841d49651d46811d44741d427f1d4076
theorem ok43 : Good r43 m43 m44 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G6
