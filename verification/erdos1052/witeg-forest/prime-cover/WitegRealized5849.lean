prelude
import WitegRealizedStep5849
import FlagSound
import ClosurePart021

namespace WitegRealized5849
open WitegForest WitegBalance WitegGenuineDispatch WitegRow5849 WitegPrimePoolCover WitegCoveredBranch

theorem lower {c : Config} {z m d : Nat} {cost : Nat → Nat}
    (strict : d < m) (s : State) (flag : lowerFlag s = true) : ¬ Realized c z m d cost s := by
  rintro ⟨pending,real⟩
  have below : s.ratio.lt target = true := below_target real.balance strict (by decide)
  rw [lowerFlag_sound flag] at below
  contradiction

theorem branches {c : Config} {z m d : Nat} {cost : Nat → Nat}
    (base : c.w=5849) (largeZ : 2^53 ≤ z) (strict : d<m)
    (s : State) (es : List Entry) (guard : CanExpand s)
    (cert : checked 5849 (effective s) s.tags es = true) (state : Realized c z m d cost s) :
    ∃ t, some t ∈ coveredChildren (effective s) s es ∧ Realized c z m d cost t :=
  covered_step base largeZ strict s es guard.2 cert state

/-- The stock-decided 130-state row now needs only the semantic upper flag.
All lower flags and internal covered-child implications are discharged for
realized states and the original certified table. -/
theorem excludes {c : Config} {z m d : Nat} {cost : Nat → Nat}
    (base : c.w=5849) (largeZ : 2^53 ≤ z) (strict : d<m)
    (upper : (∀ l ∈ WitegPruneRow5849.levels, HasFloors l) →
      ∀ s, upperFlag s = true → ¬ Realized c z m d cost s) :
    ¬ Realized c z m d cost ⟨2048,[31,223,607],Fraction.one⟩ :=
  root_excluded ⟨lower strict,upper,branches base largeZ strict⟩

#print axioms lower
#print axioms branches
#print axioms excludes
end WitegRealized5849
