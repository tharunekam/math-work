import Ruliology.CellularAutomata.Rule30StripCertificates

/-! Independent finite-strip certificate for the primitive length-21
center word A(7)B(7). This check uses the sponsor's original scalar
strip certificate, independently of the general six-site envelope. -/
namespace W51.SponsorMixedSevenExample
open Ruliology.CellularAutomata.Rule30StripCertificates

def word : List Bool := [false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, true, false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem period21 : ¬EventuallyWord word :=
  not_eventually_word_strip word 6 2 (by decide) (by decide) (by decide +kernel)

#print axioms period21
end W51.SponsorMixedSevenExample
