import CheckGuarded
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000
namespace PrintableCertified11621
open WitegForest
theorem accepted : WitegPrintableSingle.test .ordinary 11621 "!1vKkav:;]&dYa[s38P" = true := by decide +kernel
theorem rejected : (searchMode 11621 53 .ordinary).unresolved = 0 := WitegPrintableSingle.single _ _ _ accepted
#print axioms accepted
#print axioms rejected
end PrintableCertified11621
