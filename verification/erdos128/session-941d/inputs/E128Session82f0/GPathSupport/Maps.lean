import E128Session82f0.GPathSupport.Defs
import W160Mask

/- Session sess-20261211-2255-82f0. Conditional support adapter only.
The donor statement/graph/energy follow the immutable W9061605 GPath emitter
f3cf526450479c738223ebe74b4e9262641d5741; all fourteen maps follow W160.
W9061604 certificate/search, W160 fiber lift, W17 rounding, and the original
@AmfixXx/@sanchan Vega graph credits are preserved. No donor certificate or
registered sixteen-vertex theorem is asserted by this conditional module. -/

set_option autoImplicit false
noncomputable section

namespace E128Session82f0.GPathSupport
open scoped BigOperators

private def label : W160VegaRounding.V → Nat
  | .inl i => i.val
  | .inr i => 8 + i.val

private def supportMasks : Array Nat := #[32638, 32671, 32719, 32733, 32750, 32755, 32764, 49022, 49055, 49103, 49117, 49134, 49139, 49148]

private def images : Array (Array Nat) := #[
  #[0, 0, 0, 7, 9, 9, 1, 0, 4, 3, 2, 6, 10, 5, 8, 0],
  #[9, 9, 7, 0, 0, 0, 0, 1, 10, 6, 2, 3, 4, 5, 8, 0],
  #[9, 7, 7, 0, 0, 0, 1, 1, 10, 6, 2, 3, 4, 5, 8, 0],
  #[9, 0, 7, 0, 0, 0, 1, 1, 10, 6, 2, 3, 4, 5, 8, 0],
  #[0, 0, 0, 7, 0, 9, 1, 1, 4, 3, 2, 6, 10, 5, 8, 0],
  #[0, 0, 0, 0, 1, 1, 9, 7, 4, 5, 10, 6, 2, 3, 8, 0],
  #[0, 0, 0, 7, 7, 9, 1, 1, 4, 3, 2, 6, 10, 5, 8, 0],
  #[0, 0, 0, 7, 9, 9, 1, 0, 6, 10, 5, 4, 3, 2, 0, 8],
  #[9, 9, 7, 0, 0, 0, 0, 1, 3, 4, 5, 10, 6, 2, 0, 8],
  #[9, 7, 7, 0, 0, 0, 1, 1, 3, 4, 5, 10, 6, 2, 0, 8],
  #[9, 0, 7, 0, 0, 0, 1, 1, 3, 4, 5, 10, 6, 2, 0, 8],
  #[0, 0, 0, 7, 0, 9, 1, 1, 6, 10, 5, 4, 3, 2, 0, 8],
  #[0, 0, 0, 0, 1, 1, 9, 7, 6, 2, 3, 4, 5, 10, 0, 8],
  #[0, 0, 0, 7, 7, 9, 1, 1, 6, 10, 5, 4, 3, 2, 0, 8]
]

def gActive (k : Fin 14) (i : W160VegaRounding.V) : Bool :=
  (supportMasks[k.val]!).testBit (label i)

def gImage (k : Fin 14) (i : W160VegaRounding.V) : X :=
  ⟨((images[k.val]!)[label i]!) % 11, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem preserves_edges : ∀ (k : Fin 14) (i j : W160VegaRounding.V),
    gActive k i = true → gActive k j = true → W160VegaRounding.adj i j →
    rel (gImage k i) (gImage k j) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem core_image : ∀ (k : Fin 14) (p : Fin 8),
    gActive k (.inl p) = true → selected (gImage k (.inl p)) = true := by
  decide +kernel

end E128Session82f0.GPathSupport
