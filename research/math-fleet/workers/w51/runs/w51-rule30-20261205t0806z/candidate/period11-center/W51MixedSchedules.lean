import W51MixedCertificate
import W51RankClock
import W51Word13Physical

namespace W51.MixedBurstGate
open W51.Word13

private def frame (s : Nat → Int → Bool) (t : Nat) : Nat :=
  encode8 (s t 1) (s t 2) (s t 3) (s t 4) (s t 5) (s t 6) (s t 7) (s t 8)

private theorem advance (s : Nat → Int → Bool) (update : Evolves s) (t : Nat) :
    frame s (t+1)=step8 (s t 0) (s t 9) (frame s t) := by
  unfold frame
  rw [update t 1,update t 2,update t 3,update t 4,update t 5,update t 6,update t 7,update t 8]
  exact update8 _ _ _ _ _ _ _ _ _ _

/-- No legal periodic schedule of the nine bursts can persist at the center.
Every burst ends in at least ten white ticks. Its duration and the next
burst may be chosen independently on each visit to a terminal phase. -/
theorem no_schedule (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (N p : Nat) (pos : 0<p) (phase : Nat → Nat)
    (bound : ∀ t, phase t<123) (route : ∀ t, ∃ choice : Nat, choice<10 ∧ phase (t+1)=nextPhase (phase t) choice)
    (clock : ∀ t, phase (t+p)=phase t) : ¬ (∀ t : Nat, s (N+t) 0=emitBit (phase t)) := by
  intro center
  let x := fun t : Nat => frame s (N+t)
  let r := fun t : Nat => MixedBurstGate.rank (phase t) (x t)
  let k := fun t : Nat => MixedBurstGate.kind (phase t) (x t)
  have next (t : Nat) : x (t+1)=step8 (emitBit (phase t)) (s (N+t) 9) (x t) := by
    rw [← center t]
    exact advance s update (N+t)
  have good (t : Nat) : r (t+1)<r t ∨
      (r (t+1)=r t ∧ k (t+1)=k t ∧ k t<4 ∧
        gate (phase t) (x t)=(MixedBurstGate.pattern (k t)).testBit (phase t)) := by
    obtain ⟨choice,valid,move⟩ := route t
    have h := MixedBurstGate.checked (phase t) (bound t) choice valid
      ⟨x t,bound8 _ _ _ _ _ _ _ _⟩ (s (N+t) 9)
    simpa only [MixedBurstGate.Good,r,k,← move,← next t] using h
  obtain ⟨T,c,_,fixed⟩ := W51.RankClock.eventual
    (observed := fun t => gate (phase t) (x t))
    (predict := fun c t => (MixedBurstGate.pattern c).testBit (phase t)) good
  have west (t : Nat) : s (N+t) (-1)=xor (emitBit (phase (t+1))) (gate (phase t) (x t)) := by
    have h := update (N+t) 0
    change s (N+t+1) 0=xor (s (N+t) (-1)) (s (N+t) 0 || s (N+t) 1) at h
    rw [show N+t+1=N+(t+1) by omega,center (t+1),center t] at h
    unfold gate x frame
    rw [first8,h]
    have flip (a b : Bool) : a=xor (xor a b) b := by cases a <;> cases b <;> rfl
    exact flip _ _
  apply no_west_pair s start update (N+T) p pos
  · intro t late
    let n := t-(N+T)
    have lo : N+(T+n)=t := by dsimp [n]; omega
    have hi : N+(T+(n+p))=t+p := by omega
    have h := west (T+(n+p))
    have g := west (T+n)
    rw [hi,fixed (n+p),show T+(n+p)+1=(T+n+1)+p by omega,clock (T+n+1),
      show T+(n+p)=T+n+p by omega,clock (T+n)] at h
    rw [lo,fixed n] at g
    exact h.trans g.symm
  · intro t late
    have lo : N+(t-N)=t := by omega
    have hi : N+(t-N+p)=t+p := by omega
    have h := center (t-N+p)
    have g := center (t-N)
    rw [hi,clock (t-N)] at h
    rw [lo] at g
    exact h.trans g.symm

#print axioms no_schedule
end W51.MixedBurstGate
