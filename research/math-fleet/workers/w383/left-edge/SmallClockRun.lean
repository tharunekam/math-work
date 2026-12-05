import ClockGeometry

namespace Rule30AdaptiveRun
open Rule30LeftClocks Rule30PairSeparation Rule30SettledRun

theorem small_clock_run (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x) (law : RuleLaw x)
    (a K n h P : Nat) (b : Bool) (pos : 0<P) (shape : h=K+8*P+6)
    (outer : 8*P*(h+2)≤a) (small : clock (site x) h≤2*P)
    (run : ∀t<n, x (a+t) 0=b) : n≤a-K := by
  let v := site x
  have base := site_base x seed law
  have chain := site_chain x law
  have cover := age_covers pos outer
  let p := clock v h
  have ppos : 0<p := clock_pos v h
  have lim : p≤2*P := small
  have mul : h*p≤8*P*(h+2) := by
    rw [Nat.mul_comm h p]
    exact Nat.mul_le_mul (by omega) (by omega)
  have pref := prefix_bound v base chain h
  have inside (i : Nat) (hi : i≤K+4*(p+1)+1) (t : Nat) :
      orbitPair x i (a+t+p)=orbitPair x i (a+t) :=
    pair_clock x h (h*p) p a i pref (by omega) (by omega) t
  cases b with
  | false => exact settled_white x seed law a K p n ppos (by omega) inside run
  | true =>
    exact settled_black x seed law a K p n ppos (by omega)
      (fun i hi => inside i (by omega)) run

end Rule30AdaptiveRun
#print axioms Rule30AdaptiveRun.small_clock_run
