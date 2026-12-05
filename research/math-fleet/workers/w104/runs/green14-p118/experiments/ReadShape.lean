import ConstructedPacking

namespace Green14Packed.Sweep.Iteration

structure PackedTree where
  shape : Shape
  flags : Nat
  points : Nat

/-- Decode binary preorder data. Reaching the supplied depth gives a leaf.
Every result is a complete binary partition, independently of the input integers. -/
def readShape : Nat → Nat → Nat → PackedTree
  | 0, flags, points => ⟨.leaf, flags, points⟩
  | depth+1, flags, points =>
    if flags.testBit 0 then
      let t := readShape depth (flags >>> 1) (points >>> 8)
      let f := readShape depth t.flags t.points
      ⟨.split (Fin.ofNat 218 (points &&& 255)) t.shape f.shape, f.flags, f.points⟩
    else ⟨.leaf, flags >>> 1, points⟩

end Green14Packed.Sweep.Iteration
