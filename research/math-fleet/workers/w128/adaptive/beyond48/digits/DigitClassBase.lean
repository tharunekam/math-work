import DigitCover
import ReplayBase46

namespace FourTermInterval.AffineCover.DigitCover

theorem classLeaf {yes no : List Nat} {d z : Nat} (ws : Weighted 45 bankWith32)
    (h : checkPacked 23 d z ws yes no = true) : Classification46.Branch yes no :=
  Classification46.fromUpper (checked ws h) (bankWith32_sound (fun _ => Dual32.upperBound))

end FourTermInterval.AffineCover.DigitCover
