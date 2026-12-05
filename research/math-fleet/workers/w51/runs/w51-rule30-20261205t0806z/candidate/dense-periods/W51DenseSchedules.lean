import W51DenseGate
import W51RankClock
import W51Word13Physical

namespace W51.DenseGate
open W51.Word13

private def frame (s : Nat → Int → Bool) (t : Nat) : Nat :=
  encode (s t 1) (s t 2) (s t 3) (s t 4) (s t 5) (s t 6)

private theorem advance (s : Nat → Int → Bool) (update : Evolves s) (t : Nat) :
    frame s (t+1)=step (s t 0) (s t 7) (frame s t) := by
  unfold frame
  rw [update t 1,update t 2,update t 3,update t 4,update t 5,update t 6]
  exact encode_step _ _ _ _ _ _ _ _

/-- Every periodic schedule of the dense clock is excluded from the
singleton center for every onset. Black and white run lengths can vary. -/
theorem no_schedule (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (N p : Nat) (pos : 0<p) (phase : Nat → Nat)
    (bound : ∀ t, phase t<15) (route : ∀ t, ∃ wait, phase (t+1)=nextPhase (phase t) wait)
    (clock : ∀ t, phase (t+p)=phase t) : ¬ (∀ t : Nat, s (N+t) 0=centerBit (phase t)) := by
  intro center
  let x := fun t : Nat => frame s (N+t)
  let r := fun t : Nat => DenseGate.rank (phase t) (x t)
  let k := fun t : Nat => DenseGate.kind (phase t) (x t)
  have next (t : Nat) : x (t+1)=step (centerBit (phase t)) (s (N+t) 7) (x t) := by
    rw [← center t]
    exact advance s update (N+t)
  have good (t : Nat) : r (t+1)<r t ∨
      (r (t+1)=r t ∧ k (t+1)=k t ∧ k t<2 ∧
        gate (phase t) (x t)=(DenseGate.pattern (k t)).testBit (phase t)) := by
    obtain ⟨wait,move⟩ := route t
    have h := DenseGate.checked (phase t) (x t) (bound t) (encode_bound _ _ _ _ _ _) (s (N+t) 7) wait
    simpa only [DenseGate.Good,r,k,← move,← next t] using h
  obtain ⟨T,c,_,fixed⟩ := W51.RankClock.eventual
    (observed := fun t => gate (phase t) (x t))
    (predict := fun c t => (DenseGate.pattern c).testBit (phase t)) good
  have west (t : Nat) : s (N+t) (-1)=xor (centerBit (phase (t+1))) (gate (phase t) (x t)) := by
    have h := update (N+t) 0
    change s (N+t+1) 0=xor (s (N+t) (-1)) (s (N+t) 0 || s (N+t) 1) at h
    rw [show N+t+1=N+(t+1) by omega,center (t+1),center t] at h
    unfold gate x frame
    rw [first_bit,h]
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
end W51.DenseGate
