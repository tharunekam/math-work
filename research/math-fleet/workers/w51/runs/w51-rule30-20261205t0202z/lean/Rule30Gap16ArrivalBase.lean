import Rule30Gap16Arrival
import Rule30Gap16Singleton

namespace W51.Gap16Packed.ArrivalCertificate
open W51.Gap16Packed.Chain W51.Gap16Packed.Arrival

theorem advanceFrom (t n x : Nat) (h : ticks cap t 1=x) :
    packed 87867 (t+n)=ticks cap n x :=
  (append_ticks cap t n 1).trans (congrArg (ticks cap n) h)

theorem transport (check : Nat → Bool) (t x : Nat)
    (h : packed 87867 t=x) (ok : check x=true) : check (packed 87867 t)=true :=
  (congrArg check h).trans ok

end W51.Gap16Packed.ArrivalCertificate
