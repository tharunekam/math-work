import ClockExtension

/-! A prefix clock, its explicit transient bound, and the markers of a clock doubling. -/
namespace Rule30LeftClocks
open Classical

noncomputable def clock (v : Nat → Nat → Bool) : Nat → Nat
  | 0 => 1
  | j+1 =>
    let p := clock v j
    @ite Nat (EventuallyPeriodic (v (j+1)) p) (Classical.propDecidable _) p (2*p)

def Prefix (v : Nat → Nat → Bool) (n T p : Nat) :=
  ∀i, i≤n → PeriodicFrom (v i) T p

def Chain (v : Nat → Nat → Bool) := ∀j, Update (v j) (v (j+1)) (v (j+2))

theorem clock_keep {v : Nat → Nat → Bool} {j : Nat}
    (h : EventuallyPeriodic (v (j+1)) (clock v j)) : clock v (j+1)=clock v j := by
  simp [clock,h]

theorem clock_jump {v : Nat → Nat → Bool} {j : Nat}
    (h : ¬ EventuallyPeriodic (v (j+1)) (clock v j)) : clock v (j+1)=2*clock v j := by
  simp [clock,h]

theorem clock_pos (v : Nat → Nat → Bool) (n : Nat) : 0<clock v n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    by_cases h : EventuallyPeriodic (v (n+1)) (clock v n)
    · rwa [clock_keep h]
    · rw [clock_jump h]; omega

theorem clock_le_pow (v : Nat → Nat → Bool) (n : Nat) : clock v n≤2^n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ]
    by_cases h : EventuallyPeriodic (v (n+1)) (clock v n)
    · rw [clock_keep h]; omega
    · rw [clock_jump h]; omega

private theorem double_clock {f : Nat → Bool} {T P : Nat} (h : PeriodicFrom f T P) :
    PeriodicFrom f T (2*P) := by
  intro t ht
  rw [show t+2*P=t+P+P by omega,h (t+P) (by omega),h t ht]

theorem prefix_bound (v : Nat → Nat → Bool) (base : ∀t, v 0 t=false ∧ v 1 t=false) (law : Chain v)
    (n : Nat) : Prefix v n (n*clock v n) (clock v n) := by
  induction n with
  | zero =>
    intro i hi t ht
    have ei : i=0 := by omega
    rw [ei,(base _).1,(base _).1]
  | succ n ih =>
    let P := clock v n
    let T := n*P
    have pos : 0<P := clock_pos v n
    have info : Prefix v n T P := ih
    have baseOne : EventuallyPeriodic (v 1) P := ⟨0,fun t _ => (base _).2.trans (base t).2.symm⟩
    by_cases old : EventuallyPeriodic (v (n+1)) P
    · have cs : clock v (n+1)=P := clock_keep old
      rw [cs]
      intro i hi t ht
      have e : (n+1)*P=T+P := Nat.succ_mul n P
      rw [e] at ht
      by_cases last : i=n+1
      · subst i
        by_cases first : n=0
        · subst n
          exact (base _).2.trans (base _).2.symm
        · let m := n-1
          have a1 : m+1=n := by dsimp [m]; omega
          have a2 : m+2=n+1 := by dsimp [m]; omega
          have u := law m
          rw [a1,a2] at u
          exact extend_existing pos u (info m (by dsimp [m]; omega)) (info n (Nat.le_refl _)) old t ht
      · exact info i (by omega) t (by omega)
    · have cs : clock v (n+1)=2*P := clock_jump old
      rw [cs]
      intro i hi t ht
      have bound : T≤(n+1)*(2*P) := Nat.mul_le_mul (Nat.le_succ n) (by omega)
      by_cases last : i=n+1
      · subst i
        have nonzero : n≠0 := by
          intro eq
          subst n
          exact old baseOne
        let m := n-1
        have a1 : m+1=n := by dsimp [m]; omega
        have a2 : m+2=n+1 := by dsimp [m]; omega
        have u := law m
        rw [a1,a2] at u
        exact (extend_new u (law n) (info m (by dsimp [m]; omega)) (info n (Nat.le_refl _)) old).1 t
          (by omega)
      · exact double_clock (info i (by omega)) t (by omega)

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
#print axioms Rule30LeftClocks.clock_pos
#print axioms Rule30LeftClocks.clock_le_pow
#print axioms Rule30LeftClocks.prefix_bound
#print axioms Rule30LeftClocks.jump_marks
