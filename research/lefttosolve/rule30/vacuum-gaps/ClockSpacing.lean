import AdaptiveClocks

/-! At most one strict clock doubling occurs in any five successive positions. -/
namespace Rule30LeftClocks

theorem gap_five {v : Nat → Nat → Bool} (base : ∀t, v 0 t=false ∧ v 1 t=false)
    (law : Chain v) (i j : Nat) (ij : i<j)
    (bi : ¬EventuallyPeriodic (v (i+1)) (clock v i))
    (bj : ¬EventuallyPeriodic (v (j+1)) (clock v j)) : i+5≤j := by
  have iz : i≠0 := by
    intro eq
    subst i
    exact bi ⟨0,fun t _ => (base _).2.trans (base t).2.symm⟩
  let m := i-1
  have u := law m
  rw [show m+1=i by dsimp [m]; omega,show m+2=i+1 by dsimp [m]; omega] at u
  have pref := prefix_bound v base law i
  have broken : ∀t, ¬PeriodicFrom (v (i+1)) t (clock v i) := fun t h => bi ⟨t,h⟩
  obtain ⟨_,a,b,c,d⟩ := after_jump u (law i) (law (i+1)) (law (i+2))
    (pref m (by dsimp [m]; omega)) (pref i (Nat.le_refl _)) broken
  obtain ⟨T,off,_⟩ := jump_marks base law j bj
  have obstruction (on : Recurrent (v j) true) : False := by
    obtain ⟨t,ht,hv⟩ := on T
    rw [off t ht] at hv
    contradiction
  by_cases small : j<i+5
  · have choices : j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 := by omega
    rcases choices with h|h|h|h <;> subst j
    · exact False.elim (obstruction a)
    · exact False.elim (obstruction b)
    · exact False.elim (obstruction c)
    · exact False.elim (obstruction d)
  · omega

theorem five_step_bound {v : Nat → Nat → Bool} (base : ∀t, v 0 t=false ∧ v 1 t=false)
    (law : Chain v) (n : Nat) : clock v (n+5)≤2*clock v n := by
  rcases two_crossings v n (n+5) (by omega) with bound|two
  · exact bound
  · obtain ⟨i,j,lo,ij,hi,bi,bj,_⟩ := two
    have gap := gap_five base law i j ij bi bj
    omega

theorem five_power_bound {v : Nat → Nat → Bool} (base : ∀t, v 0 t=false ∧ v 1 t=false)
    (edge : ∀t, v 2 t=true) (law : Chain v) (s : Nat) : clock v (5*s+2)≤2^s := by
  induction s with
  | zero =>
    have a : clock v 1=clock v 0 := clock_keep ⟨0,fun t _ => (base _).2.trans (base t).2.symm⟩
    have b : clock v 2=clock v 1 := clock_keep ⟨0,fun t _ => (edge _).trans (edge t).symm⟩
    change clock v 2≤1
    rw [b,a]
    exact Nat.le_refl 1
  | succ s ih =>
    rw [show 5*(s+1)+2=5*s+2+5 by omega,Nat.pow_succ]
    have h := five_step_bound base law (5*s+2)
    omega

end Rule30LeftClocks
#print axioms Rule30LeftClocks.gap_five
#print axioms Rule30LeftClocks.five_step_bound
#print axioms Rule30LeftClocks.five_power_bound
