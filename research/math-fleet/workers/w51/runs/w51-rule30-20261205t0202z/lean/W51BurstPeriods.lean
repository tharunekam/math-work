import W51BurstSchedules

namespace W51.BurstGate
open W51.Word13

private theorem clipped (n : Nat) :
    phaseBit (min n 12)=decide (n=0 ∨ n=2 ∨ n=3) := by
  have small : ∀ i : Fin 13, phaseBit i.val=decide (i.val=0 ∨ i.val=2 ∨ i.val=3) := by decide +kernel
  have h := small ⟨min n 12, by omega⟩
  simpa only [show (min n 12=0)=(n=0) from propext (by omega),
    show (min n 12=2)=(n=2) from propext (by omega),
    show (min n 12=3)=(n=3) from propext (by omega)] using h

private theorem route_clipped (p : Nat) (large : 13≤p) (t : Nat) :
    ∃ wait, min ((t+1)%p) 12=nextPhase (min (t%p) 12) wait := by
  have b := Nat.mod_lt t (by omega : 0<p)
  have step : (t+1)%p=(t%p+1)%p := by
    rw [Nat.add_mod t 1 p,Nat.mod_eq_of_lt (show 1<p by omega)]
  by_cases last : t%p+1=p
  · refine ⟨false,?_⟩
    rw [step,last,Nat.mod_self,show min (t%p) 12=12 by omega]
    decide
  · rw [step,Nat.mod_eq_of_lt (show t%p+1<p by omega)]
    by_cases late : 12≤t%p
    · refine ⟨true,?_⟩
      rw [show min (t%p) 12=12 by omega,show min (t%p+1) 12=12 by omega]
      decide
    · refine ⟨false,?_⟩
      rw [show min (t%p) 12=t%p by omega,show min (t%p+1) 12=t%p+1 by omega]
      simp only [nextPhase,if_neg (show t%p≠12 by omega)]

/-- For every p at least thirteen and every onset, no p-periodic tail with
exactly black residues 0, 2 and 3 can occur in the singleton center. -/
theorem excludes_all_long (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (p N : Nat) (large : 13≤p) :
    ¬ (∀ t : Nat, s (N+t) 0=decide (t%p=0 ∨ t%p=2 ∨ t%p=3)) := by
  let phase := fun t : Nat => min (t%p) 12
  intro h
  apply no_schedule s start update N p (by omega) phase (fun t => by dsimp [phase]; omega)
    (route_clipped p large) (fun t => by simp [phase])
  intro t
  simpa only [phase,clipped] using h t

#print axioms excludes_all_long
end W51.BurstGate
