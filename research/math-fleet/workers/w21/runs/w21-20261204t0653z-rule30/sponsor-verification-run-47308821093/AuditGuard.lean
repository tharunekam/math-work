import Ruliology.CellularAutomata.Rule30HorizontalVocabulary
import W21Rule30.SponsorAllLateBands
import W21Rule30.SponsorUniformBands

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Definitional guard: comparison is at one physical site measured from the later front.
example (u t k : Nat) : (_root_.MathFleetW21Rule30.SponsorBands.pastDiff u t k) ↔ (_root_.Ruliology.CellularAutomata.Rule30Jen.cell t ((k : Int) - u) ≠ _root_.Ruliology.CellularAutomata.Rule30Jen.cell u ((k : Int) - u)) := Iff.rfl

example : (∀ b q : Nat, 0 < q → ∃ E : Nat, b ≤ E ∧ ∃ T : Nat, ∀ a : Nat, T ≤ a → ∀ y : Int → Bool, _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier.Periodic q y → ¬ _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier.Match (b : Int) (E : Int) (_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier.edgeRow a) y) := @_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier.no_periodic_strip
#check @_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier.no_periodic_strip
#print "W21_SPONSOR_AUDIT_7a176bf8431a593dc685247ccbb1c0f2"
#print axioms _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier.no_periodic_strip

example : (∀ {b p E a : Nat}, 0 < p → (∀ j : Int, (b : Int) ≤ j → j ≤ ((b+2^(2*p)+E : Nat) : Int) → _root_.Ruliology.CellularAutomata.Rule30Jen.cell a (j-a) = _root_.Ruliology.CellularAutomata.Rule30Jen.cell (a+p) (j-a)) → ∃ q : Nat, 0 < q ∧ q ≤ 2^(2*p) ∧ ∃ y : Int → Bool, _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier.Periodic q y ∧ ∀ j : Int, ((b+2^(2*p) : Nat) : Int) ≤ j → j ≤ (E : Int) → _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier.edgeRow a j = y j) := @_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.EdgePeriod.local_return_model
#check @_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.EdgePeriod.local_return_model
#print "W21_SPONSOR_AUDIT_60a66e41c2be968a9e4bf351d3493378"
#print axioms _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.EdgePeriod.local_return_model

example : (∀ (p b : Nat), 0 < p → ∃ e t0 : Nat, ∀ t : Nat, t0 ≤ t → ∃ j : Nat, b ≤ j ∧ j ≤ e ∧ _root_.Ruliology.CellularAutomata.Rule30Jen.cell t ((j : Int) - t) ≠ _root_.Ruliology.CellularAutomata.Rule30Jen.cell (t+p) ((j : Int) - t)) := @_root_.MathFleetW21Rule30.SponsorBands.fixed_lag_band
#check @_root_.MathFleetW21Rule30.SponsorBands.fixed_lag_band
#print "W21_SPONSOR_AUDIT_cdb4326473e9fdd1177369bd924e1f0f"
#print axioms _root_.MathFleetW21Rule30.SponsorBands.fixed_lag_band

example : (∀ b : Nat, ∃ R : Nat, b ≤ R ∧ ∃ T : Nat, R < T ∧ ∀ u : Nat, T ≤ u → ∀ t : Nat, t < u → ∃ k : Nat, b ≤ k ∧ k ≤ R ∧ _root_.MathFleetW21Rule30.SponsorBands.pastDiff u t k) := @_root_.MathFleetW21Rule30.SponsorBands.all_late_past_hit
#check @_root_.MathFleetW21Rule30.SponsorBands.all_late_past_hit
#print "W21_SPONSOR_AUDIT_19e39a31bc809e9e522de4b88788b6cf"
#print axioms _root_.MathFleetW21Rule30.SponsorBands.all_late_past_hit

example : (∀ M b : Nat, ∃ R : Nat, b ≤ R ∧ ∃ T : Nat, R < T ∧ ∀ u : Nat, T ≤ u → ∀ t : Nat, t < u → ∃ js : List Nat, js.length = M ∧ js.Nodup ∧ ∀ j ∈ js, b ≤ j ∧ j ≤ R ∧ _root_.MathFleetW21Rule30.SponsorBands.pastDiff u t j) := @_root_.MathFleetW21Rule30.SponsorBands.all_late_past_hamming
#check @_root_.MathFleetW21Rule30.SponsorBands.all_late_past_hamming
#print "W21_SPONSOR_AUDIT_f68791e37add4c1033bd9138339def6d"
#print axioms _root_.MathFleetW21Rule30.SponsorBands.all_late_past_hamming

