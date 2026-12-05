prelude
import Init.Omega

/-! Finite temporal separation of spatial column pairs at the moving Rule 30 edge. -/

namespace Rule30PairSeparation

abbrev Pair := Bool × Bool

/-- Left inversion in the frame moving one site left per time step. -/
def back (now later : Pair) : Pair :=
  (xor later.2 (now.1 || now.2), now.1)

/-- Two independent time origins are allowed, so the bound also separates all
cyclic rotations when the columns are on a common periodic tail. Row 0 is the
permanently white outer pair and row 1 is the white/black boundary pair. -/
theorem separated (v : Nat → Nat → Pair)
    (zero : ∀ t, v 0 t=(false,false)) (one : ∀ t, v 1 t=(false,true))
    (step : ∀ i t, v i t=back (v (i+1) t) (v (i+1) (t+1)))
    (j i : Nat) (lt : i<j) (r s : Nat) :
    ∃ k, k<j ∧ v i (r+k) ≠ v j (s+k) := by
  have down (a t : Nat) : v (a-1) t=back (v a t) (v a (t+1)) := by
    cases a with
    | zero => simp [zero,back]
    | succ a => exact step a t
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases jz : j=0
    · subst j
      have iz : i=0 := by omega
      subst i
      exact ⟨0,by omega,by simp [zero,one]⟩
    · obtain ⟨k,hk,apart⟩ := ih (i-1) (by omega)
      by_cases first : v i (r+k)=v (j+1) (s+k)
      · by_cases second : v i (r+(k+1))=v (j+1) (s+(k+1))
        · have left := down i (r+k)
          have right := step j (s+k)
          rw [show r+k+1=r+(k+1) by omega,first,second] at left
          exact False.elim (apart (left.trans right.symm))
        · exact ⟨k+1,by omega,second⟩
      · exact ⟨k,by omega,first⟩

end Rule30PairSeparation
#print axioms Rule30PairSeparation.separated
