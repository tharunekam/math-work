prelude
import Masks6
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G6
def r44 : List (List Nat) := unpack 36 0x1f3a541f396d1f37691f34491f33381f323f1f313b1f28471f27431f264f1f253d1f22631f215d1e6d751e65731e617e1e5f7c1e5c7d1e5b711e5a701e596f1e57831e4d641e4c561e4b841e45821e444a1e43741e42811e417f1e406a1e3f761e3d7a1e3c631e3b531e3a79
theorem ok44 : Good r44 m44 m45 36 := by
  constructor <;> decide +kernel
def r45 : List (List Nat) := unpack 36 0x203140202b3620292e2028822027482026562025502023302022742021641f82841f7a7c1f74801f727d1f70771f68751f647f1f61711f5f6a1f5e731f5c7e1f5a6b1f57591f56661f516f1f50651f4e6c1f4c671f4a601f48831f464b1f44811f42781f407b1f3e551f3c79
theorem ok45 : Good r45 m45 m46 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G6
