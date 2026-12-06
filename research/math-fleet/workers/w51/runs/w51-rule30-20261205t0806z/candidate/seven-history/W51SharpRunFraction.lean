import W51WaveSharpResult
import W51ShieldArithmetic

/-! An integer black-run bound with no free relay parameter. The
physical shield and all its finite ranks are those of W51WaveSharpResult.
Renaud Bosdure's black-run geometry and the sponsor's Rule30PulseRelay
provide the four-tick horizon per pair. -/
namespace W51.SharpRunFraction

open W51.SevenHistory W51.BlackWave W51.SharpWaveResult

def pairs (P r : Nat) := (P-r+3)/4

/-- The ceiling choice is minimal and maximizes the scope of the
verified moving-pair estimate for fixed P and r. -/
theorem exact_rounding (P r : Nat) :
    (∃ j : Nat, P-r≤4*j ∧ 7*j-j/5+2≤r) ↔
    7*pairs P r-pairs P r/5+2≤r := by
  unfold pairs
  constructor
  · rintro ⟨j,cover,ready⟩
    omega
  · intro h
    exact ⟨(P-r+3)/4,by omega,h⟩

theorem sufficient (P r : Nat) (proper : r<P) (slope : 17*P+70≤27*r) :
    7*pairs P r-pairs P r/5+2≤r :=
  W51.ShieldArithmetic.sufficient P r proper slope

/-- Reducing 70 to 69 fails for the numerical relay criterion.
This tests the arithmetic implication only. -/
theorem constant_optimal :
    17*42+69=27*29 ∧ ¬∃ j : Nat, 42-29≤4*j ∧ 7*j-j/5+2≤29 := by
  constructor
  · decide
  · rw [exact_rounding]
    decide

theorem bound (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T A P r : Nat) (onset : T≤A)
    (periodic : ∀ t, T≤t → s (t+P) 0=s t 0)
    (run : EndRun s A r 0) (proper : r<P) : 27*r≤17*P+69 := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨j,cover,ready⟩ := (exact_rounding P r).mpr (sufficient P r proper (by omega))
  exact no_long_black_run s start update T A P r j onset periodic run proper ready cover

#print axioms exact_rounding
#print axioms sufficient
#print axioms constant_optimal
#print axioms bound
end W51.SharpRunFraction
