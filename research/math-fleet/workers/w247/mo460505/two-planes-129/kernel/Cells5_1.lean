prelude
import Masks5
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G5
def r36 : List (List Nat) := unpack 36 0x1b4f691b4e771b4c7e1b4a751b485e1b46631b44591b42801b40571b3e5d1b39431b385a1b36841b2d311b28651b27531b264d1b25491b212c1b20451b1f3f1b1d341a74751a69771a60661a5f781a5a811a58801a57671a55591a547f1a4d791a4b731a474c1a3a3b1a3946
theorem ok36 : Good r36 m36 m37 36 := by
  constructor <;> decide +kernel
def r37 : List (List Nat) := unpack 36 0x1c43591c42741c41801c40631c3f571c3b3e1c383a1c375a1c36501c35841c2e311c28721c27661c26761c254e1c232d1c222c1c212f1c20581c1f461c1e341c1d291b7c7f1b76781b737b1b72821b707d1b6b6f1b6a831b66811b61681b606e1b5c6d1b58641b54711b527a
theorem ok37 : Good r37 m37 m38 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G5
