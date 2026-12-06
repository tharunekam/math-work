import W51WhitePeriodGrowth
import W51RefinedComplete

namespace W51.RefinedWhiteGrowth
open W51.SevenHistory W51.SparseWhiteExtremal

theorem period (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (pos : 0<P) (clock : ∀ t, T≤t → s (t+P) 0=s t 0)
    (k : Nat) (white : count (fun t => s t 0) T P=k) :
    80^k*(129*P+1004)≤209^k*1004 :=
  W51.WhitePeriodGrowth.period W51.RefinedComplete.law s start update T P pos clock k white

theorem from_two (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (pos : 0<P) (clock : ∀ t, T≤t → s (t+P) 0=s t 0)
    (k : Nat) (white : count (fun t => s t 0) T P=2+k) :
    80^k*(129*P+1004)≤209^k*5132 :=
  W51.WhitePeriodGrowth.from_two W51.RefinedComplete.law s start update T P pos clock k white

#print axioms period
#print axioms from_two
end W51.RefinedWhiteGrowth
