import W51DelayObservation
import W51AdaptivePairTransfer

/-! Convert the accumulated physical waiting time into the spatial width
needed to predict a later wait. The 93/11 specialization uses the
adaptive score law as an explicit hypothesis. -/
namespace W51.ObservationGrowth
open W51.BlackPairDelay W51.MovingPair W51.ResetPathExact W51.DelayObservation
open W51.AdaptivePairPotential

theorem elapsed_uncons (word n : Nat) :
    elapsed word (n+1)=delay word+elapsed (reset word) n := by
  induction n with
  | zero => simp [elapsed,orbit]
  | succ n ih =>
    change elapsed word (n+1)+delay (orbit word (n+1))=
      delay word+(elapsed (reset word) n+delay (orbit (reset word) n))
    rw [ih,orbit_shift,Nat.add_assoc]

/-- To predict the (n+2)nd wait, the last two waits use their exact
fifteen-cell decoder. Earlier resets cost their actual wait plus two. -/
theorem observed_after (n a b : Nat)
    (same : Agree (15+2*n+elapsed a n) a b) :
    delay (orbit a (n+1))=delay (orbit b (n+1)) := by
  induction n generalizing a b with
  | zero => exact second a b same
  | succ n ih =>
    let k := 15+2*n+elapsed (reset a) n
    have sum := elapsed_uncons a n
    have clock : delay a=delay b := delay_of_agree (fun i hi => same i (by omega))
    have next : Agree k (reset a) (reset b) := reset_precise k a b clock (by
      intro i hi
      exact same i (by dsimp [k] at hi; omega))
    have read := ih (reset a) (reset b) next
    simpa only [orbit_shift] using read

private theorem full_step (law : W51.AdaptivePairTransfer.FiniteLaw) (word : Nat) :
    11*delay word+potential (reset word)≤93+potential word := by
  let short := word%2^40
  have agreement : Agree 40 short word := mod_agree 40 word
  have clock := delay_of_agree (a := short) (b := word) (fun i hi => agreement i (by omega))
  have bound := delay_le short
  have next : Agree 29 (reset short) (reset word) :=
    reset_precise 29 short word clock (fun i hi => agreement i (by omega))
  have same (x y : Nat) (h : Agree 29 x y) : potential x=potential y :=
    (potential_mod x).trans ((congrArg potential (mod_of_agree h)).trans (potential_mod y).symm)
  have step := law short (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [clock,same (reset short) (reset word) next,
    same short word (fun i hi => agreement i (by omega))] at step
  exact step

theorem accumulated (law : W51.AdaptivePairTransfer.FiniteLaw) (word n : Nat) :
    11*elapsed word n+potential (orbit word n)≤93*n+potential word := by
  induction n with
  | zero => simp [elapsed,orbit]
  | succ n ih =>
    have next := full_step law (orbit word n)
    change 11*(elapsed word n+delay (orbit word n))+potential (reset (orbit word n))≤
      93*(n+1)+potential word
    omega

/-- Every later delay is read from a uniformly bounded initial window.
The finite law gives asymptotic spatial cost at most 115/11 per reset. -/
theorem finite_window (law : W51.AdaptivePairTransfer.FiniteLaw) (n : Nat) :
    Decodes (n+1) (15+2*n+(93*n+45)/11) := by
  intro a b same
  have total := accumulated law a n
  have cap := potential_bound a
  have bound : elapsed a n≤(93*n+45)/11 := by omega
  exact observed_after n a b (fun i hi => same i (by omega))

#print axioms elapsed_uncons
#print axioms observed_after
#print axioms accumulated
#print axioms finite_window
end W51.ObservationGrowth
