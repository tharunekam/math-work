import W51DenseGate
import W51RankClock
import W51Word13Physical

namespace W51.DenseGate

open W51.Word13

/-- Number of recorded exceptional ticks among the next n steps from A. -/
def exceptions (bad : Nat → Bool) (A : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => exceptions bad A n + if bad (A+n) then 1 else 0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem rank_table : ∀ (i : Fin 15) (x : Fin 64), rank i.val x.val≤32 := by decide +kernel

theorem bounded_rank (i x : Nat) (hi : i<15) (hx : x<64) : rank i x≤32 :=
  rank_table ⟨i,hi⟩ ⟨x,hx⟩

private theorem telescope (r : Nat → Nat) (bad : Nat → Bool)
    (down : ∀ t, r (t+1)≤r t) (spend : ∀ t, bad t=true → r (t+1)<r t)
    (A n : Nat) : exceptions bad A n + r (A+n) ≤ r A := by
  induction n with
  | zero => simp [exceptions]
  | succ n ih =>
    have le := down (A+n)
    rw [exceptions]
    change (exceptions bad A n + (if bad (A+n) then 1 else 0)) + r (A+n+1) ≤ r A
    cases h : bad (A+n) with
    | false => simp only [Bool.false_eq_true,if_false,Nat.add_zero]; omega
    | true => have drop := spend (A+n) h; simp only [if_true]; omega

def prediction (mode : Bool) (i : Nat) : Bool :=
  (if mode then 0x607f else 0x3f7f : Nat).testBit i

/-- For any initial configuration and any admissible (even aperiodic)
dense clock, two explicit gate responses suffice after a total budget of
at most 32 exceptional transition ticks. Each unexpected response or
change of response mode is charged to that budget. -/
theorem bounded_exceptions (s : Nat → Int → Bool) (update : Evolves s) (N : Nat)
    (phase : Nat → Nat) (bound : ∀ t, phase t<15)
    (route : ∀ t, ∃ wait, phase (t+1)=nextPhase (phase t) wait)
    (center : ∀ t, s (N+t) 0=centerBit (phase t)) :
    ∃ mode : Nat → Bool,
      ∀ A n, exceptions (fun t => decide (mode (t+1)≠mode t ∨
        (s (N+t) 0 || s (N+t) 1)≠prediction (mode t) (phase t))) A n≤32 := by
  let x (t : Nat) := encode (s (N+t) 1) (s (N+t) 2) (s (N+t) 3)
    (s (N+t) 4) (s (N+t) 5) (s (N+t) 6)
  let r (t : Nat) := rank (phase t) (x t)
  let k (t : Nat) := kind (phase t) (x t)
  let mode (t : Nat) := k t != 0
  let bad (t : Nat) := decide (mode (t+1)≠mode t ∨
    (s (N+t) 0 || s (N+t) 1)≠prediction (mode t) (phase t))
  have step_ (t : Nat) : x (t+1)=step (centerBit (phase t)) (s (N+t) 7) (x t) := by
    unfold x
    rw [show N+(t+1)=N+t+1 by omega,update (N+t) 1,update (N+t) 2,update (N+t) 3,
      update (N+t) 4,update (N+t) 5,update (N+t) 6,←center t]
    exact encode_step _ _ _ _ _ _ _ _
  have effects (t : Nat) : r (t+1)<r t ∨ (r (t+1)=r t ∧ bad t=false) := by
    obtain ⟨wait,go⟩ := route t
    have h := checked (phase t) (x t) (bound t) (encode_bound _ _ _ _ _ _) (s (N+t) 7) wait
    rcases h with drop|⟨same,cls,limit,matches⟩
    · exact Or.inl (by simpa only [r,go,step_ t] using drop)
    · right
      have a : r (t+1)=r t := by simpa only [r,go,step_ t] using same
      have b : k (t+1)=k t := by simpa only [k,go,step_ t] using cls
      have read : gate (phase t) (x t)=(s (N+t) 0 || s (N+t) 1) := by
        unfold gate x
        rw [first_bit,center t]
      have c : (s (N+t) 0 || s (N+t) 1)=prediction (mode t) (phase t) := by
        rw [←read,matches]
        change (pattern (k t)).testBit (phase t) = prediction (k t != 0) (phase t)
        by_cases eq : k t=0
        · simp [prediction,pattern,eq]
        · simp [prediction,pattern,eq]
      refine ⟨a,?_⟩
      simp [bad,mode,b,c]
  refine ⟨mode,fun A n => ?_⟩
  have est := telescope r bad (fun t => (effects t).elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1))
    (fun t yes => (effects t).elim id (fun h => Bool.noConfusion (h.2.symm.trans yes))) A n
  have boundA : r A≤32 := bounded_rank (phase A) (x A) (bound A) (encode_bound _ _ _ _ _ _)
  change exceptions bad A n≤32
  omega

#print axioms bounded_rank
#print axioms bounded_exceptions
end W51.DenseGate
