prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r20 : List (List Nat) := unpack 36 0xc1f2c0c1c700c1b6c0c1a6a0c19660c185c0c17580c16760c156d0c14330c13270c12280c11240c0e1e0c0d2e0b80820b76790b727c0b707e0b6e7a0b6c7d0b6a780b66770b60690b5e7b0b5c840b5a730b58830b56710b54620b525b0b50610b4e630b4c6f0b4a530b434d
theorem ok20 : Good r20 m20 m21 36 := by
  constructor <;> decide +kernel
def r21 : List (List Nat) := unpack 36 0xd10300c6e790c6b7e0c65780c60770c5f690c5d7c0c59730c57840c567b0c55710c52830c515b0c4f620c4d630c4c7d0c4b6f0c4a610c49530c42440c41640c3d820c3c750c3b7a0c3a810c397f0c32720c315e0c30800c2f3e0c2a540c29500c26400c25740c23340c212d
theorem ok21 : Good r21 m21 m22 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
