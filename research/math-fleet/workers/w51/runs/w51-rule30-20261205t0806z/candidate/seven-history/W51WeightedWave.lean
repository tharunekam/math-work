import W51WeightedReset
import W51DriverExtension
import W51ShieldLightRay
import W51WavePeriod

/-! The white-ended pulse geometry of Rule30PulseRelay transfers any
uniform two-cell deadline to adjacent-column synchronization. -/

namespace W51.WeightedWave
open W51.SevenHistory W51.BlackWave W51.WaveHorizon W51.ShieldLightRay

def Deadline (time : Nat → Nat) : Prop :=
  ∀ (f : Nat → Bool) (k t : Nat), time (k+1)≤t →
    black f t (2*k+1)=false ∧ black f t (2*k+2)=true

theorem of_weight (w a b cap : Nat) (apos : 0<a) (value : Nat → Nat)
    (modular : ∀ x, value x=value (x%2^w)) (bounded : ∀ x, value x≤cap)
    (law : W51.WeightedReset.Law w a b value) : Deadline (fun n => (b*n+cap)/a) := by
  intro f k t late
  let u := black f
  let s := W51.DriverExtension.full u
  have update : Evolves s := W51.DriverExtension.evolves u (black_step f)
  have wall (n : Nat) (_ : 0≤n) : s n 0=true :=
    (W51.DriverExtension.east_value u n 0).trans (black_zero f n)
  have pair := W51.WeightedReset.permanent_pair w a b cap apos value modular bounded law
    s update 0 0 wall k t (by simpa only [Nat.zero_add] using late)
  rw [show (0 : Int)+2*(k : Int)+1=((2*k+1 : Nat) : Int) by omega,
    show (0 : Int)+2*(k : Int)+2=((2*k+2 : Nat) : Int) by omega] at pair
  exact ⟨(W51.DriverExtension.east_value u t (2*k+1)).symm.trans pair.1,
    (W51.DriverExtension.east_value u t (2*k+2)).symm.trans pair.2⟩

theorem pulse (time : Nat → Nat) (deadline : Deadline time)
    (s : Nat → Int → Bool) (update : Evolves s) (A r k : Nat) (c : Int)
    (run : EndRun s A r c) (ready : time (k+1)≤r+2*k) :
    Pulse (later (window s A c) r) k := by
  let u := window s A c
  have drive (n : Nat) (hn : n<r) : u n 0=true := by
    simpa only [u,window,Int.natCast_zero,Int.add_zero] using
      run.1 (A+n) (by omega) (by omega)
  have off : u r 0=false := by
    simpa only [u,window,Int.natCast_zero,Int.add_zero] using run.2
  exact pulse_of_shield u (window_step s update A c) r k (time (k+1)) drive off
    (deadline (u 0) k) ready

theorem physical (time : Nat → Nat) (deadline : Deadline time)
    (s v : Nat → Int → Bool) (hs : Evolves s) (hv : Evolves v)
    (A B r j : Nat) (c d : Int) (rs : EndRun s A r c) (rv : EndRun v B r d)
    (ready : ∀ k, k<j → time (k+1)≤r+2*k)
    (same : ∀ n, s (A+r+n) c=v (B+r+n) d) (t : Nat) (early : t<4*j) :
    s (A+r+t) (c+1)=v (B+r+t) (d+1) := by
  let u := later (window s A c) r
  let w := later (window v B d) r
  have shared (n : Nat) : u n 0=w n 0 := by
    simpa only [u,w,later,window,Nat.add_assoc,Int.natCast_zero,Int.add_zero] using same n
  have result := agreement u w
    (later_step _ r (window_step s hs A c)) (later_step _ r (window_step v hv B d))
    shared j (fun k hk => pulse time deadline s hs A r k c rs (ready k hk))
      (fun k hk => pulse time deadline v hv B r k d rv (ready k hk)) t early
  simpa only [u,w,later,window,Nat.add_assoc,Int.natCast_one] using result

theorem excludes (time : Nat → Nat) (deadline : Deadline time)
    (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T A P r j : Nat) (onset : T≤A) (periodic : ∀ t, T≤t → s (t+P) 0=s t 0)
    (run : EndRun s A r 0) (proper : r<P) (ready : ∀ k, k<j → time (k+1)≤r+2*k)
    (covered : P-r≤4*j) : False :=
  W51.WavePeriod.excludes_of_agreement s start update T A P r j onset periodic run proper covered
    (fun U V ru rv same t ht =>
      physical time deadline s s update update U V r j 0 0 ru rv ready same t ht)

#print axioms Deadline
#print axioms of_weight
#print axioms pulse
#print axioms physical
#print axioms excludes
end W51.WeightedWave
