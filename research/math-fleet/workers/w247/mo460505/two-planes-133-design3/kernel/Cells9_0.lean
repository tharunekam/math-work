prelude
import Masks9
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G9
def r66 : List (List Nat) := unpack 36 0x3c6d7e3c65723c5f623c4d543c49683c45483c43523c415e3c3f7a3c3d4c3b76773b6e7e3b6d813b66723b65833b60623b5f733b55703b4e543b4d633b46483b45593b44523b435b3b425e3b416b3b407a3b3f7b3b3e4c3b3d693a6b7c3a63703a5d603a536e3a4d563a4766
theorem ok66 : Good r66 m66 m67 36 := by
  constructor <;> decide +kernel
def r67 : List (List Nat) := unpack 36 0x3f4a4c3f495d3f48563f475f3f46613f45703f447e3f437f3e777a3e6f803e6b733e61643e59823e57723e4f563e4b6a3e474a3e45543e43603e3f4e3d70803d6f833d68733d676c3d62643d61753d50563d4f653d484a3d475b3d46543d455d3d44603d436d3d404e3d3f51
theorem ok67 : Good r67 m67 m68 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G9
