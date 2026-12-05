prelude
import Masks5
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G5
def r40 : List (List Nat) := unpack 36 0x1b2a791b24531b22451b1e471a67841a565b1a4e831a4d811a4b5a1a4a781a494c1a45801a427f1a3e551a3d541a38771a37591a36411a34821a33681a32481a317a1a30531a2f5c1a2e441a2d761a2b401a2a351a29461a28521a27721a26501a25701a243a1a236c1a227c
theorem ok40 : Good r40 m40 m41 36 := by
  constructor <;> decide +kernel
def r41 : List (List Nat) := unpack 36 0x1c35841c33461c31761c2f401c2d821c2b6c1c297a1c274a1c253a1c23481c216e1c1f3e1c1d701b6a831b66821b5a611b54701b526e1b4f691b4a6c1b486f1b466d1b445c1b435b1b424d1b41721b40811b3e7a1b3a761b38711b36841b34511b32751b30651b2e3f1b2c6b
theorem ok41 : Good r41 m41 m42 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G5
