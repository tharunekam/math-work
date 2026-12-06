import W51DenseSchedules

namespace W51.DenseGate

/-- Compile a run of a black cells, b white cells, and black-white
into the fifteen phases. The argument n is the time within one block. -/
def blockPhase (a b n : Nat) : Nat :=
  if n<a then min n 6
  else if n<a+b then min (7+(n-a)) 12
  else if n=a+b then 13 else 14

private theorem phase_bound (a b n : Nat) : blockPhase a b n<15 := by
  unfold blockPhase
  split <;> first | omega | split <;> first | omega | split <;> omega

private theorem emits (a b n : Nat) :
    centerBit (blockPhase a b n)=decide (n<a ∨ n=a+b) := by
  have parts : (blockPhase a b n<7 ∨ blockPhase a b n=13) ↔ (n<a ∨ n=a+b) := by
    by_cases first : n<a
    · have bound : min n 6≤6 := Nat.min_le_right _ _
      simp only [blockPhase,if_pos first]
      omega
    · by_cases middle : n<a+b
      · simp only [blockPhase,if_neg first,if_pos middle,Nat.min_def]
        by_cases low : 7+(n-a)≤12
        · simp only [if_pos low] <;> omega
        · simp only [if_neg low] <;> omega
      · by_cases last : n=a+b
        · simp only [blockPhase,if_neg first,if_neg middle,if_pos last]
          exact ⟨fun _ => Or.inr last,fun _ => Or.inr True.intro⟩
        · simp only [blockPhase,if_neg first,if_neg middle,if_neg last]
          omega
  unfold centerBit
  by_cases yes : n<a ∨ n=a+b
  · rw [decide_eq_true (parts.mpr yes),decide_eq_true yes]
  · rw [decide_eq_false (fun h => yes (parts.mp h)),decide_eq_false yes]

set_option maxHeartbeats 400000 in
private theorem inside (a b n : Nat) (ha : 7≤a) (hb : b=4 ∨ 6≤b) (away : n+1<a+b+2) :
    ∃ wait, blockPhase a b (n+1)=nextPhase (blockPhase a b n) wait := by
  refine ⟨decide (n+1<a ∨ (a≤n ∧ n+1<a+b)),?_⟩
  simp only [blockPhase,Nat.min_def,nextPhase,decide_eq_true_eq]
  repeat' first | omega | split

private theorem starts (a b : Nat) (ha : 7≤a) : blockPhase a b 0=0 := by
  unfold blockPhase; rw [if_pos (by omega)]; rfl

private theorem tick (a b t : Nat) (ha : 7≤a) (hb : b=4 ∨ 6≤b) :
    ∃ wait, blockPhase a b ((t+1)%(a+b+2))=nextPhase (blockPhase a b (t%(a+b+2))) wait := by
  let P := a+b+2
  change ∃ wait, blockPhase a b ((t+1)%P)=nextPhase (blockPhase a b (t%P)) wait
  have upper : t%P<P := Nat.mod_lt _ (by dsimp [P]; omega)
  have step : (t+1)%P=(t%P+1)%P := by
    rw [Nat.add_mod t 1 P,Nat.mod_eq_of_lt (show 1<P by dsimp [P]; omega)]
  by_cases last : t%P+1=P
  · refine ⟨false,?_⟩
    have endAt : blockPhase a b (t%P)=14 := by
      change t%P+1=a+b+2 at last
      have index : t%P=a+b+1 := by omega
      rw [index,blockPhase,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [step,last,Nat.mod_self,starts a b ha,endAt]
    decide
  · have lower : t%P+1<P := by omega
    rw [step,Nat.mod_eq_of_lt lower]
    exact inside a b (t%P) ha hb lower

/-- At every onset and rotation, all blocks with a≥7 black cells, then
b=4 or b≥6 white cells, then black-white, are excluded from the center. -/
theorem excludes_rotated (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : W51.Word13.Evolves s) (a b N rot : Nat) (ha : 7≤a) (hb : b=4 ∨ 6≤b) :
    ¬ (∀ t, s (N+t) 0=decide ((t+rot)%(a+b+2)<a ∨ (t+rot)%(a+b+2)=a+b)) := by
  let P := a+b+2
  let phase (t : Nat) := blockPhase a b ((t+rot)%P)
  have bound (t : Nat) : phase t<15 := phase_bound _ _ _
  have route (t : Nat) : ∃ wait, phase (t+1)=nextPhase (phase t) wait := by
    simpa only [phase,P,show t+1+rot=t+rot+1 by omega] using tick a b (t+rot) ha hb
  have clock (t : Nat) : phase (t+P)=phase t := by
    unfold phase
    rw [show t+P+rot=(t+rot)+P by omega,Nat.add_mod_right]
  intro word
  apply no_schedule s start update N P (by dsimp [P]; omega) phase bound route clock
  intro t
  simpa only [phase,P,emits] using word t

#print axioms excludes_rotated
end W51.DenseGate
