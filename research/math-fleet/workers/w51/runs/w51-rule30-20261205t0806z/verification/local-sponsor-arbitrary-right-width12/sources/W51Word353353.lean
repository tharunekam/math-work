import W51Word353353Stage00
import W51Word353353Stage01
import W51Word353353Stage02
import W51Word353353Stage03
import W51Word353353Stage04
import W51Word353353Stage05
import W51Word353353Stage06
import W51Word353353Stage07
import W51Word353353Stage08
import W51Word353353Stage09
import W51Word353353Stage10
import W51Word353353Stage11
import W51Word353353Stage12
import W51Word353353Stage13
import W51Word353353Stage14
import W51Word353353Stage15
import W51Word353353Stage16
import W51Word353353Stage17
import W51Word353353Stage18
import W51Word353353Stage19
import W51Word353353Stage20
import W51Word353353Stage21
import W51Word353353Stage22

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip Ruliology.CellularAutomata.Rule30GateTrapWords Ruliology.CellularAutomata.Rule30PeriodTwoSideways

theorem forbidden (R : Nat → Bool) (s : Nat) (late : 1≤s) : ¬Reads (u R) s word := by
  refine excludes 11 word masks rfl rfl ?_ R s late
  intro u
  rcases u with ⟨i,hi⟩
  change i<23 at hi
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; exact checked0
  · subst i; exact checked1
  · subst i; exact checked2
  · subst i; exact checked3
  · subst i; exact checked4
  · subst i; exact checked5
  · subst i; exact checked6
  · subst i; exact checked7
  · subst i; exact checked8
  · subst i; exact checked9
  · subst i; exact checked10
  · subst i; exact checked11
  · subst i; exact checked12
  · subst i; exact checked13
  · subst i; exact checked14
  · subst i; exact checked15
  · subst i; exact checked16
  · subst i; exact checked17
  · subst i; exact checked18
  · subst i; exact checked19
  · subst i; exact checked20
  · subst i; exact checked21
  · subst i; exact checked22

#print axioms forbidden
end W51.CausalW51Word353353
