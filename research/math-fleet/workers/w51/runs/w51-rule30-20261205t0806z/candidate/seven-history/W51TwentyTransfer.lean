import W51WeightedReset
import W51TwentyPotential

/-! The twenty-cell weighted law transfers from a finite certificate to
arbitrary physical Rule 30 evolutions. Successive arrivals use the same
seven-bit delay as the eighteen-cell construction. -/

namespace W51.TwentyTransfer
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.MovingPairGrowth
open W51.TwentyPotential

def FiniteLaw : Prop :=
  ∀ word, word<2^31 → 11*delay word+potential (reset word)≤95+potential word

theorem weighted (law : W51.TwentyTransfer.FiniteLaw) (s : Nat → Int → Bool)
    (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ h, h<9 → s (A+h) c=true) :
    11*delay (sample s A c)+potential (snapshot 20 s (A+delay (sample s A c)) (c+2))≤
      95+potential (snapshot 20 s A c) :=
  W51.WeightedReset.weighted 20 11 95 potential potential_mod law s update A c black

theorem deadline (law : W51.TwentyTransfer.FiniteLaw) (s : Nat → Int → Bool)
    (update : Evolves s) (A : Nat) (c : Int)
    (wall : ∀ t, A≤t → s t c=true) (n : Nat) :
    arrival s A c n≤A+(95*n+18)/11 :=
  W51.WeightedReset.deadline 20 11 95 18 (by decide) potential potential_mod potential_bound
    law s update A c wall n

theorem permanent_pair (law : W51.TwentyTransfer.FiniteLaw) (s : Nat → Int → Bool)
    (update : Evolves s) (A : Nat) (c : Int)
    (wall : ∀ t, A≤t → s t c=true) (n t : Nat)
    (late : A+(95*(n+1)+18)/11≤t) :
    s t (c+2*(n : Int)+1)=false ∧ s t (c+2*(n : Int)+2)=true :=
  settled s update A c wall n t (Nat.le_trans (W51.TwentyTransfer.deadline law s update A c wall (n+1)) late)

#print axioms FiniteLaw
#print axioms weighted
#print axioms deadline
#print axioms permanent_pair
end W51.TwentyTransfer
