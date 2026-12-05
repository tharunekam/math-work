import FlatBase
import FlatPivotAdapter
namespace W386FlatPivotSample
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def tokens : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => (w &&& 16383)::tokens n (w >>> 14)
def hs := tokens 125 0x1a2b5bc968311397c335711b16c41711599841659857055c2168859e84410b1449c5bcc0025c506485a247c65c49a5535d5b614c80d713708ae43864d8436f085837dcd7c03348ad001400611adb625ab1b721fe58c907bc8042f54e63365d7c6357d1c51bf96f72f58e64366089e386cd86149937b35e0de32038e1c361c2c43304e6236593232f6ccd15bb885558c0df435e537c2158df635ed32e14bc15f20c9b75527cefb35190cb02205a842c17ef1c4045e5681b6a6dd8d5946047d246147da56645ad43acd483bf427a1c3d3c552bc7f852d05a34688d5a
def pv : Nat := 0x3bf40e4063bd6df5ee38f3284583873853773dc39a43b3fc3bb2ce41441000218d25244141c45a49376210475b48a0f42774c57940dc1f34ad77c10800501f0d53d42a922445f45222a26018f3c35157e46e55f43a731e4183c55177e627b4c97981a07754a419027d4cb79a2ac3c15137e233132f33f4041ef1ed4a777632b1f14ab77a2d31a41b80d73c62636875961b70d91ce2af4273483ca42d31c6d15e039543239f44641f1d059b68a2662683461bd44f45c3e734c5e36d2
#time theorem numeric : W386Pivot.walk 2304 W386Flat.db pv hs (W386Flat.db 4063) = W386Flat.db 7031 := by decide +kernel
#time theorem admissible : ((4063::hs).all (fun i => decide (i<7031 ∧ W386Flat.db i<2^2304)))=true := by decide +kernel
theorem learned {p : Nat → Prop} (hop : ∀ i, p i → ¬p (W386Sweep.opp i))
    (earlier : ∀ j, j<7031 → W386Sweep.Holds p (W386Flat.db j)) : W386Sweep.Holds p (W386Flat.db 7031) :=
  W386Pivot.consequence hop W386Flat.db 7031 4063 hs pv admissible numeric earlier
end W386FlatPivotSample
#print axioms W386FlatPivotSample.learned
