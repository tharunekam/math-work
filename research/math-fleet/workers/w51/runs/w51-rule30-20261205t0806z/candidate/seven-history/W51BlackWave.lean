import W51SevenHistory

/-! A black run ending in white releases a moving white endpoint. The
two-site nine-tick reset is due to Rule30PrizeKit's Rule30BlackRuns and
Rule30FiniteBlackRuns. The complete seven-tick relay and its repetition are published in
Rule30PulseRelay, sponsor PR393, submission R30-20261122-a963b5.
This module supplies an independent core-Lean formulation of those
results for the local Evolves predicate. The source credits Renaud
Bosdure's moving-wall geometry, and Rule30SparseWhitePeriods credits
Andy Norris and Jesse for the iterated cascade. -/

namespace W51.BlackWave
open W51.SevenHistory

def EndRun (s : Nat → Int → Bool) (A r : Nat) (c : Int) : Prop :=
  (∀ t, A≤t → t<A+r → s t c=true) ∧ s (A+r) c=false

private def code (b : Bool) : Nat := if b then 1023 else 511

private theorem driver_table : ∀ b : Bool, ∀ i : Fin 10,
    (code b).testBit i.val=(if i.val=9 then b else true) := by decide +kernel

set_option maxHeartbeats 0 in
private theorem pair_table : ∀ b : Bool, ∀ x : Fin 2048,
    (east (code b) x.val 9).testBit 0=false ∧ (east (code b) x.val 9).testBit 1=true := by decide +kernel

theorem pair_nine (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (black : ∀ t, t<9 → s (A+t) c=true) :
    s (A+9) (c+1)=false ∧ s (A+9) (c+2)=true := by
  let b := s (A+9) c
  let f (j : Nat) := s A (c+((j+1 : Nat) : Int))
  let x := pack f 11 0
  have wall (j : Nat) (hj : j<10) : (code b).testBit j=s (A+j) c := by
    have bit := driver_table b ⟨j,hj⟩
    change (code b).testBit j=(if j=9 then b else true) at bit
    rw [bit]
    by_cases z : j=9
    · subst j; rfl
    · rw [if_neg z,black j (by omega)]
  have seed (j : Nat) (hj : j≤10) : x.testBit j=s A (c+((j+1 : Nat) : Int)) := by
    simpa only [x,f,Nat.zero_add] using packed_value f 11 0 j (by omega)
  have first := transfer s update A c 10 (code b) x wall seed 9 0 (by decide)
  have second := transfer s update A c 10 (code b) x wall seed 9 1 (by decide)
  have bits := pair_table b ⟨x,packed_bound f 11 0⟩
  exact ⟨first.symm.trans bits.1,second.symm.trans bits.2⟩

theorem settled (s : Nat → Int → Bool) (update : Evolves s) (A r t : Nat) (c : Int)
    (run : EndRun s A r c) (lo : A+9≤t) (hi : t≤A+r) :
    s t (c+1)=false ∧ s t (c+2)=true := by
  have h := pair_nine s update (t-9) c (fun j hj => run.1 (t-9+j) (by omega) (by omega))
  rwa [show t-9+9=t by omega] at h

theorem release (s : Nat → Int → Bool) (update : Evolves s) (A r : Nat) (c : Int)
    (run : EndRun s A r c) (long : 9≤r) :
    s (A+r) (c+1)=false ∧ s (A+r) (c+2)=true ∧
    s (A+r+1) (c+1)=true ∧ s (A+r+1) (c+2)=true ∧ s (A+r+2) (c+2)=false := by
  obtain ⟨left,right⟩ := settled s update A r (A+r) c run (by omega) (by omega)
  have one : s (A+r+1) (c+1)=true := by
    rw [update,show c+1-1=c by omega,show c+1+1=c+2 by omega,run.2,left,right] <;> rfl
  have two : s (A+r+1) (c+2)=true := by
    rw [update,show c+2-1=c+1 by omega,left,right] <;> simp
  have off : s (A+r+2) (c+2)=false := by
    rw [show A+r+2=(A+r+1)+1 by omega,update,show c+2-1=c+1 by omega,one,two] <;> simp
  exact ⟨left,right,one,two,off⟩

theorem shift (s : Nat → Int → Bool) (update : Evolves s) (A r : Nat) (c : Int)
    (run : EndRun s A r c) (long : 9≤r) : EndRun s (A+9) (r-7) (c+2) := by
  have pulse := release s update A r c run long
  have endpoint : A+9+(r-7)=A+r+2 := by omega
  refine ⟨?_,?_⟩
  · intro t lo hi
    by_cases before : t≤A+r
    · exact (settled s update A r t c run lo before).2
    · obtain rfl : t=A+r+1 := by omega
      exact pulse.2.2.2.1
  · rw [endpoint]
    exact pulse.2.2.2.2

theorem cascade (s : Nat → Int → Bool) (update : Evolves s) (A r : Nat) (c : Int)
    (run : EndRun s A r c) (k : Nat) (long : 7*k+2≤r) :
    EndRun s (A+9*k) (r-7*k) (c+2*(k : Int)) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero] using run
  | succ k ih =>
    have nxt := shift s update (A+9*k) (r-7*k) (c+2*(k : Int)) (ih (by omega)) (by omega)
    rwa [show A+9*k+9=A+9*(k+1) by omega,show r-7*k-7=r-7*(k+1) by omega,
      show c+2*(k : Int)+2=c+2*((k+1 : Nat) : Int) by omega] at nxt

#print axioms pair_nine
#print axioms settled
#print axioms release
#print axioms shift
#print axioms cascade
end W51.BlackWave
