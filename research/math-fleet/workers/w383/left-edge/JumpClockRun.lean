import ClockGeometry

namespace Rule30AdaptiveRun
open Rule30LeftClocks Rule30PairSeparation Rule30SettledRun

theorem jump_clock_run (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x) (law : RuleLaw x)
    (a K n i j h P : Nat) (b : Bool) (pos : 0<P)
    (outer : 8*P*(h+2)≤a) (ki : K+2≤i) (ij : i<j) (jh : j<h)
    (bi : ¬EventuallyPeriodic (site x (i+1)) (clock (site x) i))
    (bj : ¬EventuallyPeriodic (site x (j+1)) (clock (site x) j))
    (cj : clock (site x) (j+2)≤8*P) (run : ∀t<n, x (a+t) 0=b) : n≤a-K := by
  let v := site x
  have base := site_base x seed law
  have chain := site_chain x law
  have cover := age_covers pos outer
  let p := clock v (j+2)
  have ppos : 0<p := clock_pos v (j+2)
  have lim : p≤8*P := cj
  have mul : (j+2)*p≤8*P*(h+2) := by
    rw [Nat.mul_comm (j+2) p]
    exact Nat.mul_le_mul lim (by omega)
  have pref := prefix_bound v base chain (j+2)
  have both (s : Nat) (lo : K+2≤s) (hi : s≤j)
      (bad : ¬EventuallyPeriodic (v (s+1)) (clock v s)) : Mark x a (s-2) := by
    obtain ⟨T,off,on⟩ := jump_marks base chain s bad
    exact actual_mark x a s (by omega)
      (constant_from_cycle ppos (pref s (by omega)) off a (Nat.le_trans mul outer))
      (constant_from_cycle ppos (pref (s+2) (by omega)) on a (Nat.le_trans mul outer))
  have first := both i ki (by omega) bi
  have second := both j (by omega) (Nat.le_refl _) bj
  cases b with
  | false =>
    exact white_two_marks x seed law a K n (i-2) (j-2) (by omega)
      (by omega) (by omega) first second run
  | true => exact black_one_mark x law a K n (j-2) (by omega) (by omega) second run


end Rule30AdaptiveRun
#print axioms Rule30AdaptiveRun.jump_clock_run
