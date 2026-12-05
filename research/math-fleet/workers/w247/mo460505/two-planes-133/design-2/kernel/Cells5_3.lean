prelude
import Masks5
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G5
def r40 : List (List Nat) := unpack 36 0x1b4b671b4a771b487a1b46751b44551b41431b3f4d1b3e521b3c821b3a5f1b38561b35841b28591b27491b265d1b25391b242e1b23311b222c1b212f1b20681b1f451b1e2a1b1d331a7b7f1a71771a63831a61791a5e6f1a5c5d1a565a1a557a1a52601a51841a4e671a4b69
theorem ok40 : Good r40 m40 m41 36 := by
  constructor <;> decide +kernel
def r41 : List (List Nat) := unpack 36 0x1c3d521c3c6e1c3b821c3a711c395f1c38421c37561c36841c35501c28781c275a1c26601c255e1c232e1c212c1c20451c1f761c1d2a1b7e811b78801b74791b6f731b6d7d1b666b1b647b1b61651b60721b5e711b5b631b5a7f1b587c1b546c1b506a1b4f831b4e511b4c76
theorem ok41 : Good r41 m41 m42 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G5
