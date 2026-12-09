module
prelude
public import Extended53CanonicalExclusions
public import Level18IntervalsFinal

@[expose] public section
namespace Extended53
/-- Every translated block has 359 consecutive odd cofactors excluded for the
level-18 exponent of the unique repeated odd prime 53. -/
theorem excluded_intervals {n : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) (i j : Nat) (hi : i<359) :
    n.factorization 53 ≠ 262144*(Level18Intervals.start + 2*i + Level18Intervals.period*j) := by
  have table : Level18Intervals.forbidden = forbidden := rfl
  apply Level18Intervals.excluded (n.factorization 53) _ j i hi
  intro d mem
  exact exclusions h unique d (table ▸ mem)
end Extended53
