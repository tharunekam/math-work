import W51ShieldBlackHalf
import W51WavePeriod

/-! A full-black pair deadline at time 9i−⌊i/5⌋ supplies the moving
pair at time T+2i−2 for a white-ended run of length 7j−⌊j/5⌋+2. -/

namespace W51.WaveSharp
open W51.SevenHistory W51.BlackWave W51.WaveHorizon W51.ShieldLightRay
open W51.ShieldRank W51.ShieldBlackHalf

def budget (j : Nat) := 7*j-j/5+2

private theorem pulse (rank : Nat → Nat) (check : ∀ w, w<2^18 → lawful rank w=true)
    (s : Nat → Int → Bool) (hs : Evolves s) (A r j : Nat) (c : Int)
    (run : EndRun s A r c) (long : budget j≤r) (k : Nat) (hk : k<j) :
    Pulse (later (window s A c) r) k := by
  let u := window s A c
  have drive (n : Nat) (hn : n<r) : u n 0=true := by
    simpa only [u,window,Int.natCast_zero,Int.add_zero] using run.1 (A+n) (by omega) (by omega)
  have off : u r 0=false := by simpa only [u,window,Int.natCast_zero,Int.add_zero] using run.2
  apply pulse_of_shield u (window_step s hs A c) r k (cost (k+1)) drive off
  · exact fun t ht => counterfactual rank check (u 0) k t ht
  · unfold cost
    unfold budget at long
    omega

theorem physical_of_certificate (rank : Nat → Nat) (check : ∀ w, w<2^18 → lawful rank w=true)
    (s v : Nat → Int → Bool) (hs : Evolves s) (hv : Evolves v)
    (A B r j : Nat) (c d : Int) (rs : EndRun s A r c) (rv : EndRun v B r d)
    (long : budget j≤r) (same : ∀ n, s (A+r+n) c=v (B+r+n) d)
    (t : Nat) (ht : t<4*j) : s (A+r+t) (c+1)=v (B+r+t) (d+1) := by
  let u := later (window s A c) r
  let w := later (window v B d) r
  have shared (n : Nat) : u n 0=w n 0 := by
    simpa only [u,w,later,window,Nat.add_assoc,Int.natCast_zero,Int.add_zero] using same n
  have a := agreement u w (later_step _ r (window_step s hs A c)) (later_step _ r (window_step v hv B d))
    shared j (pulse rank check s hs A r j c rs long) (pulse rank check v hv B r j d rv long) t ht
  simpa only [u,w,later,window,Nat.add_assoc,Int.natCast_one] using a

theorem excludes_of_certificate (rank : Nat → Nat) (check : ∀ w, w<2^18 → lawful rank w=true)
    (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T A P r j : Nat) (onset : T≤A) (periodic : ∀ t, T≤t → s (t+P) 0=s t 0)
    (run : EndRun s A r 0) (proper : r<P) (long : budget j≤r) (covered : P-r≤4*j) : False :=
  W51.WavePeriod.excludes_of_agreement s start update T A P r j onset periodic run proper covered
    (fun U V ru rv same t ht => physical_of_certificate rank check s s update update U V r j 0 0 ru rv long same t ht)

#print axioms budget
#print axioms physical_of_certificate
#print axioms excludes_of_certificate
end W51.WaveSharp
