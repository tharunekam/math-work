import W51ShieldLaw
import W51ShieldIteration

namespace W51.SharpBlackShield
open W51.ShieldTable W51.ShieldIteration W51.SevenHistory

theorem black_shield (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (n t : Nat) (enough : 44*n≤t) (black : ∀ d, d<t → s (A+d) c=true)
    (i : Nat) (hi : i<10*n) : s (A+t) (c+((i+1 : Nat) : Int))=(682 : Nat).testBit (i%10) :=
  blocks_of_certificate rank local_law s update A c n t enough black i hi

#print axioms black_shield
end W51.SharpBlackShield
