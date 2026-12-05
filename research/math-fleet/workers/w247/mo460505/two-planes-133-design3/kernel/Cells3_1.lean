prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r20 : List (List Nat) := unpack 36 0xb686e0b646d0b60780b5e6c0b5c810b5a730b58770b56670b545f0b527d0b50610b4d4f0b4c790b4a750b48660b46690b44620b426b0b3f590b3e7f0b3c5d0b3a650b38470b32510b31450b30410b2f3b0b2a5b0b294b0b28340b26740b24330b222d0b202c0b1f350b1d21
theorem ok20 : Good r20 m20 m21 36 := by
  constructor <;> decide +kernel
def r21 : List (List Nat) := unpack 36 0xc39660c38650c37470c326a0c31520c305e0c2f420c2a7a0c295c0c26400c25740c23340c212d0c1f2c0c1c680c1b640c1a800c19700c18760c17720c16600c15580c14330c13270c12280c11240c10480c0f3a0c0e1e0c0d2e0b80840b7a820b767c0b727b0b70830b6a7e
theorem ok21 : Good r21 m21 m22 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
