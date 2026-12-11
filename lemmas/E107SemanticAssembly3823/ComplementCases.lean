import CopyBatch
import E107Bounded373A639
import E107MaskSampleA639
import E107SupportShortA639
import lemmas.E107SemanticAssembly3823.ComplementCoverage

/-!
Session sess-20261211-2010-3823: source-coherent assembly of existing E107 cases.
Original proof credit remains with W9061580, W9061629, b95b, 92ea and a639;
da78 authenticated the original support-146 archive without changing proofs.
This session binds the shared source definitions and assembles their exports.
See verification/e107-reduced-9538/session-3823/completion/ for exact provenance.
This is a local Init-only research component, not official target acceptance.
-/

namespace E107SemanticAssembly3823

/-- The 182 distinct prior semantic cases, on the original shared CopyCore. -/
theorem priorRefuted (i : Nat) (hi : i ∈ priorIndices) : E107Copy91.Refuted i := by
  rcases prior_components i hi with h | h | h | h
  · exact E107Copy91.allChecked i h
  · subst i
    exact E107Bounded373A639.refuted
  · exact E107MaskSampleA639.refuted i h
  · exact E107SupportShortA639.refuted i h

#print axioms E107Copy91.allChecked
#print axioms E107Bounded373A639.refuted
#print axioms E107MaskSampleA639.refuted
#print axioms E107SupportShortA639.refuted
#print axioms priorRefuted
end E107SemanticAssembly3823
