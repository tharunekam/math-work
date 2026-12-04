import Assembly
import MobiusMultiplicative
import MobiusStatement

namespace MO516934

theorem mobiusThreshold : MO516934Statement.MobiusThreshold := by
  intro a ha
  exact hasRealMobiusExtension_iff a ha

/-- Both concrete source questions, against separately frozen statements. -/
theorem resolvedConclusions : MO516934Statement.FullSourceConclusions :=
  ⟨fullCounterexample, mobiusThreshold⟩

end MO516934
