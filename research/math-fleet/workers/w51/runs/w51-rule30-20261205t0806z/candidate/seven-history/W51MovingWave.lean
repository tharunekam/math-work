import W51MovingPairGrowth
import W51MovingPairArithmetic
import W51ShieldBlackHalf
import W51WavePeriod

/-! Conditional synchronization from the bounded moving-pair potential.
The full-black comparison and white-ended pulse geometry reuse the
published Rule30PulseRelay construction in the existing local modules. -/

namespace W51.MovingWave
open W51.SevenHistory W51.BlackWave W51.WaveHorizon W51.ShieldLightRay
open W51.MovingPair W51.MovingPairGrowth W51.MovingPairArithmetic

theorem counterfactual (certificate : FiniteLaw) (f : Nat → Bool)
    (k t : Nat) (late : (26*(k+1)+4)/3≤t) :
    black f t (2*k+1)=false ∧ black f t (2*k+2)=true := by
  let u := black f
  let s := W51.ShieldBlackHalf.full u
  have update : Evolves s :=
    W51.ShieldBlackHalf.full_step u (black_step f) (black_zero f)
  have wall (n : Nat) (_ : 0≤n) : s n 0=true :=
    (W51.ShieldBlackHalf.east u n 0).trans (black_zero f n)
  have pair := permanent_pair certificate s update 0 0 wall k t (by simpa only [Nat.zero_add] using late)
  rw [show (0 : Int)+2*(k : Int)+1=((2*k+1 : Nat) : Int) by omega,
    show (0 : Int)+2*(k : Int)+2=((2*k+2 : Nat) : Int) by omega] at pair
  simpa only [s,W51.ShieldBlackHalf.east] using pair

theorem pulse (certificate : FiniteLaw) (s : Nat → Int → Bool) (update : Evolves s)
    (A r j : Nat) (c : Int) (run : EndRun s A r c)
    (long : budget j≤r) (k : Nat) (before : k<j) :
    Pulse (later (window s A c) r) k := by
  let u := window s A c
  have drive (n : Nat) (hn : n<r) : u n 0=true := by
    simpa only [u,window,Int.natCast_zero,Int.add_zero] using
      run.1 (A+n) (by omega) (by omega)
  have off : u r 0=false := by
    simpa only [u,window,Int.natCast_zero,Int.add_zero] using run.2
  exact pulse_of_shield u (window_step s update A c) r k ((26*(k+1)+4)/3) drive off
    (fun t ht => counterfactual certificate (u 0) k t ht) (ready r j k long before)

theorem physical (certificate : FiniteLaw) (s v : Nat → Int → Bool)
    (hs : Evolves s) (hv : Evolves v) (A B r j : Nat) (c d : Int)
    (rs : EndRun s A r c) (rv : EndRun v B r d) (long : budget j≤r)
    (same : ∀ n, s (A+r+n) c=v (B+r+n) d) (t : Nat) (early : t<4*j) :
    s (A+r+t) (c+1)=v (B+r+t) (d+1) := by
  let u := later (window s A c) r
  let w := later (window v B d) r
  have shared (n : Nat) : u n 0=w n 0 := by
    simpa only [u,w,later,window,Nat.add_assoc,Int.natCast_zero,Int.add_zero] using same n
  have result := agreement u w
    (later_step _ r (window_step s hs A c)) (later_step _ r (window_step v hv B d))
    shared j (pulse certificate s hs A r j c rs long)
      (pulse certificate v hv B r j d rv long) t early
  simpa only [u,w,later,window,Nat.add_assoc,Int.natCast_one] using result

theorem excludes (certificate : FiniteLaw) (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T A P r j : Nat) (onset : T≤A)
    (periodic : ∀ t, T≤t → s (t+P) 0=s t 0)
    (run : EndRun s A r 0) (proper : r<P) (long : budget j≤r)
    (covered : P-r≤4*j) : False :=
  W51.WavePeriod.excludes_of_agreement s start update T A P r j onset periodic run proper covered
    (fun U V ru rv same t ht => physical certificate s s update update U V r j 0 0 ru rv long same t ht)

theorem excludes_fraction (certificate : FiniteLaw) (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T A P r : Nat) (onset : T≤A)
    (periodic : ∀ t, T≤t → s (t+P) 0=s t 0)
    (run : EndRun s A r 0) (proper : r<P) (enough : 5*P+23≤8*r) : False := by
  exact excludes certificate s start update T A P r ((P-r+3)/4) onset periodic run proper
    (sufficient P r proper enough) (by omega)

#print axioms counterfactual
#print axioms pulse
#print axioms physical
#print axioms excludes
#print axioms excludes_fraction
end W51.MovingWave
