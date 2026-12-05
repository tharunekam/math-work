import Dual32
import Dual51Row

namespace FourTermInterval.AffineCover.Dual90To51

theorem upperBound {s : Nat → Bool} (h : Free s 90) : count s 0 90 ≤ 51 :=
  Dual51Row.upperBound (fun _ => Dual32.upperBound) h

#print axioms upperBound

end FourTermInterval.AffineCover.Dual90To51
