import PrefixBound

/-! Every strict prefix-clock increase supplies a permanent pair of spatial markers. -/
namespace Rule30LeftClocks

theorem jump_marks {v : Nat → Nat → Bool} (base : ∀t, v 0 t=false ∧ v 1 t=false) (law : Chain v)
    (n : Nat) (broken : ¬ EventuallyPeriodic (v (n+1)) (clock v n)) :
    ∃T, (∀t, T≤t → v n t=false) ∧ (∀t, T≤t → v (n+2) t=true) := by
  have hn : n≠0 := by
    intro eq
    subst n
    exact broken ⟨0,fun t _ => (base _).2.trans (base t).2.symm⟩
  let m := n-1
  have u := law m
  rw [show m+1=n by dsimp [m]; omega,show m+2=n+1 by dsimp [m]; omega] at u
  have pref := prefix_bound v base law n
  obtain ⟨_,off,S,on⟩ := extend_new u (law n) (pref m (by dsimp [m]; omega)) (pref n (Nat.le_refl _)) broken
  exact ⟨max (n*clock v n) S,fun t ht => off t (by omega),fun t ht => on t (by omega)⟩

end Rule30LeftClocks
#print axioms Rule30LeftClocks.jump_marks
