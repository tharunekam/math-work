import AffineWireEnergy
import FlatCases

/-!
# A complete sparse-half proof from all bytes of Vega affine cell 18

The input is the genuine 228-byte strengthened-cell packet,
SHA256 6fcb0b4ab25d28e854feb42426e7fcfbfb779d90874a7c91b5c631a4302567c1. Its one policy and all
44 generators are decoded inside Lean. The cap, coefficient
bound, packed energy sign, complete tree and full input consumption are
checked before the universal sparse-half conclusion is extracted.
-/

namespace W22Vega13.AffineWireCell18Energy

open AffineWireTree AffineWireLeaf AffineWireEnergy

def bytes : Bytes := [79, 77, 65, 97, 102, 50, 18, 1, 1, 2, 128, 8, 1, 1, 0, 0, 3, 17, 105, 1, 50, 15, 47, 17, 5, 21, 5, 26, 5, 27, 5, 33, 5, 40, 1, 2, 41, 1, 0, 1, 0, 0, 1, 0, 0, 0, 44, 0, 241, 146, 1, 1, 41, 0, 24, 6, 40, 0, 34, 13, 40, 0, 36, 13, 42, 0, 38, 13, 44, 0, 43, 15, 40, 0, 38, 15, 42, 0, 39, 15, 44, 0, 1, 17, 42, 0, 30, 19, 40, 0, 185, 3, 19, 41, 0, 29, 19, 42, 0, 29, 19, 44, 0, 30, 20, 40, 0, 28, 20, 42, 0, 29, 20, 44, 0, 2, 21, 42, 0, 185, 3, 22, 41, 0, 3, 23, 40, 0, 8, 24, 42, 0, 9, 24, 44, 0, 3, 25, 44, 0, 40, 26, 40, 0, 37, 26, 41, 0, 38, 26, 42, 0, 38, 26, 44, 0, 8, 27, 40, 0, 2, 27, 42, 0, 3, 29, 44, 0, 22, 30, 40, 0, 28, 30, 42, 0, 29, 30, 44, 0, 185, 3, 31, 41, 0, 11, 32, 40, 0, 8, 32, 42, 0, 9, 32, 44, 0, 32, 33, 40, 0, 37, 33, 41, 0, 38, 33, 42, 0, 38, 33, 44, 0, 5, 39, 39, 0, 48, 39, 41, 0, 10, 39, 43, 0, 5, 43, 43]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem checked :
    checkPacket (handler (verify FlatCases.graph (fixed 27 4))) .v2 18 1
      (FlatCases.roots 18 true) bytes = true := by decide +kernel

theorem sparse_half : Solves (FlatCases.roots 18 true) FlatCases.goal :=
  packet_sparse_half FlatCases.graph (fixed 27 4) .v2 18 1 (FlatCases.roots 18 true) bytes checked

#print axioms checked
#print axioms sparse_half

end W22Vega13.AffineWireCell18Energy
