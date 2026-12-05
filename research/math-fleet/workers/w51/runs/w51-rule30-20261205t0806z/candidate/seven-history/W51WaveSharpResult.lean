import W51WaveSharp
import W51ShieldResult

namespace W51.SharpWaveResult
open W51.SevenHistory W51.BlackWave W51.ShieldTable W51.SharpBlackShield W51.WaveSharp

theorem no_long_black_run (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T A P r j : Nat) (onset : T≤A)
    (periodic : ∀ t, T≤t → s (t+P) 0=s t 0) (run : EndRun s A r 0)
    (proper : r<P) (long : 7*j-j/5+2≤r) (covered : P-r≤4*j) : False :=
  excludes_of_certificate rank local_law s start update T A P r j onset periodic run proper long covered

#print axioms no_long_black_run
end W51.SharpWaveResult
