import W51WeightedWave
import W51SharpPairPotential
import W51SharpPairArithmetic

/-! The finite weighted law on a 31-cell input entails the 17/2
pair-arrival deadline and an exclusion for sufficiently long black
runs in an eventually periodic singleton center trace. -/

namespace W51.SharpPairTransfer
open W51.SevenHistory W51.BlackWave W51.SharpPairPotential W51.SharpPairArithmetic

abbrev FiniteLaw := W51.WeightedReset.Law 20 2 17 potential

theorem deadline (law : FiniteLaw) (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (c : Int) (wall : ∀ t, A≤t → s t c=true) (n : Nat) :
    W51.MovingPairGrowth.arrival s A c n≤A+(17*n+6)/2 :=
  W51.WeightedReset.deadline 20 2 17 6 (by decide) potential potential_mod potential_bound
    law s update A c wall n

theorem excludes (law : FiniteLaw) (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s) (T A P r : Nat)
    (onset : T≤A) (periodic : ∀ t, T≤t → s (t+P) 0=s t 0)
    (run : EndRun s A r 0) (proper : r<P) (fraction : 13*P+72≤21*r) : False := by
  let j := (P-r+3)/4
  have long : budget j≤r := sufficient P r proper fraction
  exact W51.WeightedWave.excludes (fun n => (17*n+6)/2)
    (W51.WeightedWave.of_weight 20 2 17 6 (by decide) potential potential_mod potential_bound law)
    s start update T A P r j onset periodic run proper (fun k hk => ready r j k long hk)
    (by dsimp [j]; omega)

#print axioms FiniteLaw
#print axioms deadline
#print axioms excludes
end W51.SharpPairTransfer
