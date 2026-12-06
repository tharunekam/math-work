import W51ExtremalWave
import W51WhitePhaseCount

/-! The backward scan is shared with the explicit 18-bit shield bound.
This specialization uses the attained physical reset extremum. -/
namespace W51.SparseWhiteExtremal
open W51.SevenHistory W51.BlackWave W51.ExtremalWave W51.ResetExtremalCost

theorem budget_mono (j k : Nat) (before : j≤k) : budget j≤budget k := by
  have increment (i : Nat) : budget i≤budget (i+1) := by
    rw [budget]
    split <;> omega
  induction k with
  | zero =>
    have : j=0 := by omega
    subst j
    exact Nat.le_refl _
  | succ k ih =>
    by_cases atEnd : j=k+1
    · subst j
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (increment k)

def whiteSpan : Nat → Nat
  | 0 => 0
  | k+1 => whiteSpan k+budget (whiteSpan k/4+1)

private theorem span_eq (k : Nat) : whiteSpan k=spanWith budget k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change whiteSpan k+budget (whiteSpan k/4+1)=spanWith budget k+budget (spanWith budget k/4+1)
    rw [ih]

theorem period_le_white_span (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) :
    P≤whiteSpan (count (fun t => s t 0) T P) := by
  rw [span_eq]
  apply period_le_span budget budget_mono s start update T P positive clock
  intro A B r j first second ready same n early
  exact W51.WeightedWave.physical maximum W51.ExtremalWave.deadline s s update update
    A B r j 0 0 first second ((budget_iff j r).1 ready) same n early

#print axioms count
#print axioms count_period
#print axioms different_white
#print axioms budget_mono
#print axioms whiteSpan
#print axioms period_le_white_span
end W51.SparseWhiteExtremal
