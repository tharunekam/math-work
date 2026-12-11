import lemmas.E107SemanticAssembly3823.ComplementCases
import lemmas.E107SemanticAssembly3823.SemanticAssembly

/-!
Session sess-20261211-2010-3823: source-coherent assembly of existing E107 cases.
Original proof credit remains with W9061580, W9061629, b95b, 92ea and a639;
da78 authenticated the original support-146 archive without changing proofs.
This session binds the shared source definitions and assembles their exports.
See verification/e107-reduced-9538/session-3823/completion/ for exact provenance.
This is a local Init-only research component, not official target acceptance.
-/

namespace E107SemanticAssembly3823

/-- Completeness remains conditional on the exact complementary 808 indices. -/
theorem all990Refuted_of_remaining
    (remainingCases : ∀ i ∈ remainingIndices, E107Copy91.Refuted i) :
    ∀ i : Fin 990, E107Copy91.Refuted i.val := by
  intro i
  rcases covers_990 i with prior | remaining
  · exact priorRefuted i.val prior
  · exact remainingCases i.val remaining

theorem rows_false_of_remaining
    (remainingCases : ∀ i ∈ remainingIndices, E107Copy91.Refuted i) :
    ∀ h : OMA.E107ReachBridge.Table, OMA.E107ReachBridge.RowLaws h → False :=
  rows_false_of_all_refuted (all990Refuted_of_remaining remainingCases)

theorem registered_H2_of_remaining
    (remainingCases : ∀ i ∈ remainingIndices, E107Copy91.Refuted i) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  registered_H2_of_all_refuted (all990Refuted_of_remaining remainingCases)

#print axioms all990Refuted_of_remaining
#print axioms rows_false_of_remaining
#print axioms registered_H2_of_remaining
end E107SemanticAssembly3823
