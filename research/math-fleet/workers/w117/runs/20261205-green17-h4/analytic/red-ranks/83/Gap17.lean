import Three62

/-! Two reds 17 steps apart force a red among sixteen intervening even-step positions. -/
namespace Green17Gap17
open Green17Three62

theorem right {f : Nat → Bool} {n : Nat} (free : Free f n) (hit : Hit f n)
    (s d : Nat) (pos : 0<d) (fit : s+34*d<n)
    (first : f s=true) (middle : f (s+17*d)=true) :
    ∃ j : Nat, j<16 ∧ f (s+2*d+j*(2*d))=true := by
  obtain ⟨j,lt,red⟩ := hit (s+2*d) (2*d) (by omega) (by omega)
  by_cases h : j<16
  · exact ⟨j,h,red⟩
  · have eqn : j=16 := by omega
    subst j
    exact (free s (17*d) (by omega) (by omega) first middle
      (by simpa only [show s+2*d+16*(2*d)=s+2*(17*d) by omega] using red)).elim

theorem left {f : Nat → Bool} {n : Nat} (free : Free f n) (hit : Hit f n)
    (s d : Nat) (pos : 0<d) (fit : s+34*d<n)
    (middle : f (s+17*d)=true) (last : f (s+34*d)=true) :
    ∃ j : Nat, j<16 ∧ f (s+2*d+j*(2*d))=true := by
  obtain ⟨i,lt,red⟩ := hit s (2*d) (by omega) (by omega)
  cases i with
  | zero =>
    exact (free s (17*d) (by omega) (by omega) (by simpa using red) middle
      (by simpa only [show s+2*(17*d)=s+34*d by omega] using last)).elim
  | succ j =>
    refine ⟨j,by omega,?_⟩
    rw [Nat.succ_mul] at red
    simpa only [show s+2*d+j*(2*d)=s+(j*(2*d)+2*d) by omega] using red

#print axioms right
#print axioms left
end Green17Gap17
