module
public import Init

@[expose] public section
namespace E19Limb

/-- Check one palette row in low-radix order, carrying occupied and available vertex-color bits. -/
def loop (base edges : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, used, allowed => decide (used &&& allowed = used)
  | d+1, sw, cw, used, allowed =>
    let i := sw % 165
    let color := cw % 11
    let footprint := ((base >>> (11*i)) &&& 2047) <<< (11*color)
    decide (used &&& footprint = 0) &&
      loop base edges d (sw/165) (cw/11) (used ||| footprint) (allowed ||| ((edges >>> (121*i)) &&& 0x1ffffffffffffffffffffffffffffff))

def word (base : Nat) (edges : Nat → Nat) (diag : Nat → Nat)
    (validIds d w : Nat) : Bool :=
  let high := w / 165^d
  let p := high / 11^d
  validIds.testBit p && loop base (edges p) d w high 0 (diag p)

end E19Limb
