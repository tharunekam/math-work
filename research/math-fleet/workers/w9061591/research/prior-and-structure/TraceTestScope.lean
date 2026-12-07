import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-!
# Logical scope of the registered TraceTest

TraceTest alone constrains the centered vacuum expectation and the Euclidean
profile, but the correlation function is a primitive function of the tags.
From any model of this test one can keep its full profile while setting the
chosen degree-four field to zero. This transformation only asserts TraceTest.
-/

namespace MathFleet.YangMillsSpectral

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- Postcompose every n-point tag input with the constant old trace tag. -/
noncomputable def zeroTraceModel (T : Hierarchy C) : Hierarchy C :=
  { T with
    centeredTrace := 0
    correlation := fun {n} s _ x => T.correlation s (fun _ : Fin n => ⟨4,T.centeredTrace⟩) x }

theorem zeroTraceModel_field (T : Hierarchy C) : (zeroTraceModel T).centeredTrace = 0 := rfl

theorem zeroTraceModel_profile (T : Hierarchy C) (r : ℝ) :
    (zeroTraceModel T).traceTwo r = T.traceTwo r := rfl

theorem zeroTraceModel_test (T : Hierarchy C) (tr : T.TraceTest) :
    (zeroTraceModel T).TraceTest := by
  constructor
  · intro f
    change inner ℂ T.theory.fields.vacuum.val
      (T.theory.fields.field (T.toLabel 4 0) f T.theory.fields.vacuum).val = 0
    simp
  · exact tr.amplitudePositive
  · exact tr.shortDistance
  · exact tr.excludes

theorem zero_centeredTrace_consistent_relative_to_test
    (T : Hierarchy C) (tr : T.TraceTest) :
    ∃ S : Hierarchy C, S.TraceTest ∧ S.centeredTrace = 0 ∧ S.traceTwo = T.traceTwo :=
  ⟨zeroTraceModel T, zeroTraceModel_test T tr, rfl, rfl⟩

end MathFleet.YangMillsSpectral
