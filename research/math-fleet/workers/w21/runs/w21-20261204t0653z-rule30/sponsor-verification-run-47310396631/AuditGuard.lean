import Ruliology.CellularAutomata.Rule30HorizontalVocabulary
import W21Rule30.SponsorAllLateBands
import W21Rule30.SponsorUniformBands
import W21Rule30.SponsorVisibleEpoch

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Definitional guard: comparison is at one physical site measured from the later front.
example (u t k : Nat) : (_root_.MathFleetW21Rule30.SponsorBands.pastDiff u t k) ↔ (_root_.Ruliology.CellularAutomata.Rule30Jen.cell t ((k : Int) - u) ≠ _root_.Ruliology.CellularAutomata.Rule30Jen.cell u ((k : Int) - u)) := Iff.rfl

example : (∀ b q : Nat, 0 < q → ∃ E : Nat, b ≤ E ∧ ∃ T : Nat, ∀ a : Nat, T ≤ a → ∀ y : Int → Bool, _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier.Periodic q y → ¬ _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier.Match (b : Int) (E : Int) (_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier.edgeRow a) y) := @_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier.no_periodic_strip
#check @_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier.no_periodic_strip
#print "W21_SPONSOR_AUDIT_a6dd1958691d7a2487b37a77dbef9309"
#print axioms _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.BackwardBarrier.no_periodic_strip

example : (∀ {b p E a : Nat}, 0 < p → (∀ j : Int, (b : Int) ≤ j → j ≤ ((b+2^(2*p)+E : Nat) : Int) → _root_.Ruliology.CellularAutomata.Rule30Jen.cell a (j-a) = _root_.Ruliology.CellularAutomata.Rule30Jen.cell (a+p) (j-a)) → ∃ q : Nat, 0 < q ∧ q ≤ 2^(2*p) ∧ ∃ y : Int → Bool, _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier.Periodic q y ∧ ∀ j : Int, ((b+2^(2*p) : Nat) : Int) ≤ j → j ≤ (E : Int) → _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.ParityBarrier.edgeRow a j = y j) := @_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.EdgePeriod.local_return_model
#check @_root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.EdgePeriod.local_return_model
#print "W21_SPONSOR_AUDIT_7224150c722bb3616a995c66e8ed7bff"
#print axioms _root_.Ruliology.CellularAutomata.Rule30HorizontalVocabulary.EdgePeriod.local_return_model

example : (∀ (p b : Nat), 0 < p → ∃ e t0 : Nat, ∀ t : Nat, t0 ≤ t → ∃ j : Nat, b ≤ j ∧ j ≤ e ∧ _root_.Ruliology.CellularAutomata.Rule30Jen.cell t ((j : Int) - t) ≠ _root_.Ruliology.CellularAutomata.Rule30Jen.cell (t+p) ((j : Int) - t)) := @_root_.MathFleetW21Rule30.SponsorBands.fixed_lag_band
#check @_root_.MathFleetW21Rule30.SponsorBands.fixed_lag_band
#print "W21_SPONSOR_AUDIT_892b9744f95b9178269dde32baf7dbaf"
#print axioms _root_.MathFleetW21Rule30.SponsorBands.fixed_lag_band

example : (∀ b : Nat, ∃ R : Nat, b ≤ R ∧ ∃ T : Nat, R < T ∧ ∀ u : Nat, T ≤ u → ∀ t : Nat, t < u → ∃ k : Nat, b ≤ k ∧ k ≤ R ∧ _root_.MathFleetW21Rule30.SponsorBands.pastDiff u t k) := @_root_.MathFleetW21Rule30.SponsorBands.all_late_past_hit
#check @_root_.MathFleetW21Rule30.SponsorBands.all_late_past_hit
#print "W21_SPONSOR_AUDIT_455f533976d3c0e15e2c6ab71840f4a2"
#print axioms _root_.MathFleetW21Rule30.SponsorBands.all_late_past_hit

example : (∀ M b : Nat, ∃ R : Nat, b ≤ R ∧ ∃ T : Nat, R < T ∧ ∀ u : Nat, T ≤ u → ∀ t : Nat, t < u → ∃ js : List Nat, js.length = M ∧ js.Nodup ∧ ∀ j ∈ js, b ≤ j ∧ j ≤ R ∧ _root_.MathFleetW21Rule30.SponsorBands.pastDiff u t j) := @_root_.MathFleetW21Rule30.SponsorBands.all_late_past_hamming
#check @_root_.MathFleetW21Rule30.SponsorBands.all_late_past_hamming
#print "W21_SPONSOR_AUDIT_7c10ec48d891e8bc32b6b6117c29cd7f"
#print axioms _root_.MathFleetW21Rule30.SponsorBands.all_late_past_hamming

example : (∀ (p N : Nat), 0 < p → (∀ t : Nat, N ≤ t → _root_.Ruliology.CellularAutomata.Rule30Jen.cell (t+p) 0 = _root_.Ruliology.CellularAutomata.Rule30Jen.cell t 0) → ∀ K : Nat, ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n → ∀ i j : Nat, i < j → j ≤ n+K → ∃ s : Nat, s < p*n ∧ _root_.Ruliology.CellularAutomata.Rule30Jen.cell (N+p*i+s) 0 = false ∧ _root_.Ruliology.CellularAutomata.Rule30Jen.cell (N+p*i+s) 1 ≠ _root_.Ruliology.CellularAutomata.Rule30Jen.cell (N+p*j+s) 1) := @_root_.MathFleetW21Rule30.SponsorBands.visible_epoch_windows_distinct
#check @_root_.MathFleetW21Rule30.SponsorBands.visible_epoch_windows_distinct
#print "W21_SPONSOR_AUDIT_cba41705f7eb59ce9482ad9cc3a9b99e"
#print axioms _root_.MathFleetW21Rule30.SponsorBands.visible_epoch_windows_distinct

