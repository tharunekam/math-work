namespace OMA.E107CompactProof

/-- Filter the copied table in a single traversal. Pairs have the form (case,word). -/
private def matchingFrom : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | w :: ws, j =>
    if fiveWordBits w then (j,w) :: matchingFrom ws (j+1) else matchingFrom ws (j+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem caseZero_exact_coverage :
    validWords.size = 990 ∧ matchingFrom validWords.toList 0 = caseZeroCases := by
  decide +kernel

end OMA.E107CompactProof
