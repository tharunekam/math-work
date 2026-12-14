import lemmas.E1052SessionA4gm.PackedAdvance
import PackedWorklist

/-!
# Exact acceptance of the inherited packed worklist

The unchanged ced9 scanner spends one final fuel tick to inspect the empty
worklist and zero word. Its acceptance is exactly termination of the packed
cursor evaluator with one fewer tick. Combined with the exact representation
bridge, this recovers the original numeric Boolean test, with all four of its
configuration guards preserved.

Original packed worklist: sess-20261211-2240-ced9. Original action and
certificate authorship is retained in the inherited modules. Exact acceptance
bridge: sess-20261214-0603-a4gm.
-/

namespace E1052SessionA4gm

open WitegForest WitegDirective WitegStrictPools H3ResidualF2f3 E1052H3Ced9

private theorem scan_step (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel depth : Nat) (s : State) (rest : List Item) (word : Nat) :
    PackedWorklist.scan P price c (fuel + 1) ((depth + 1, some s) :: rest) word =
      match WitegPricesRun.action P price c s (digit word) with
      | .failed => false
      | .done => PackedWorklist.scan P price c fuel rest (tail word)
      | .next xs => PackedWorklist.scan P price c fuel
          (xs.map (fun x => (depth, x)) ++ rest) (tail word) := by
  simp only [PackedWorklist.scan, forceState_eq, forceNat_eq]
  rfl

/-- The inherited scanner reserves one final tick for its empty-cursor check. -/
theorem scan_iff_packedAdvance (P : Nat → Nat → Bool) (price : Nat → Fraction)
    (c : Config) (fuel : Nat) (pending : List Item) (word : Nat) :
    PackedWorklist.scan P price c (fuel + 1) pending word = true ↔
      packedAdvance P price c fuel pending word = some ([], 0) := by
  induction fuel generalizing pending word with
  | zero =>
    cases pending with
    | nil => simp [PackedWorklist.scan, packedAdvance, beq_iff_eq]
    | cons item rest =>
      rcases item with ⟨depth, child⟩
      cases child with
      | none => simp [PackedWorklist.scan, packedAdvance]
      | some s =>
        cases depth with
        | zero => simp [PackedWorklist.scan, packedAdvance]
        | succ depth =>
          rw [scan_step]
          cases WitegPricesRun.action P price c s (digit word) <;>
            simp [PackedWorklist.scan, packedAdvance]
  | succ fuel ih =>
    cases pending with
    | nil => simp [PackedWorklist.scan, packedAdvance, beq_iff_eq]
    | cons item rest =>
      rcases item with ⟨depth, child⟩
      cases child with
      | none => simp [PackedWorklist.scan, packedAdvance]
      | some s =>
        cases depth with
        | zero => simp [PackedWorklist.scan, packedAdvance]
        | succ depth =>
          rw [scan_step]
          simp only [packedAdvance, forceState_eq, forceNat_eq]
          cases WitegPricesRun.action P price c s (digit word) with
          | failed => simp
          | done => exact ih rest (tail word)
          | next xs => exact ih (xs.map (fun x => (depth, x)) ++ rest) (tail word)

/-- Existing accepted packed tests prove the unchanged original numeric test. -/
theorem original_test_of_packed_worklist_test (mode : Mode) (w cell : Nat)
    (h : PackedWorklist.test mode w cell = true) :
    WitegNumericInstructions.test mode w cell = true := by
  simp only [PackedWorklist.test, PackedWorklist.run,
    WitegDyadicDirective.forceConfig_eq, WitegDyadicDirective.forcePacket_eq,
    WitegPriceCache.withTable_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨valid, positive, cutoff, denominator⟩, accepted⟩ := h
  apply packed_test_of_advance mode w cell ((cell >>> 7).log2 + 1)
    valid positive cutoff denominator
  exact (scan_iff_packedAdvance _ _ _ _ _ _).mp accepted

end E1052SessionA4gm
