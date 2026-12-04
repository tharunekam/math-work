namespace Packing35.Rup

def tableFromWord (width data : Nat) : Nat → Nat → Nat → Table
  | 0, offset, _ => .page width ((data >>> (offset*8*width)) % (2^(8*width)))
  | depth+1, offset, stride =>
    .fork (tableFromWord width data depth offset (2*stride))
      (tableFromWord width data depth (offset+stride) (2*stride))

end Packing35.Rup
