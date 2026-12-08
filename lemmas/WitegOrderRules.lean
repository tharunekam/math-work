module
public import WitegOrderSieve
@[expose] public section
namespace WitegOrderRules
open WitegOrderSieve
def rules : List Rule := [⟨17,11,16⟩, ⟨13,11,12⟩, ⟨71,11,70⟩, ⟨233,11,232⟩, ⟨37,5,36⟩, ⟨23,11,22⟩, ⟨29,11,28⟩, ⟨19,3,18⟩, ⟨73,11,72⟩, ⟨43,5,42⟩, ⟨41,11,40⟩, ⟨89,7,88⟩, ⟨47,11,46⟩, ⟨59,11,58⟩, ⟨31,11,30⟩, ⟨79,7,78⟩]
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem checked : rules.all valid = true := by decide +kernel
theorem exact_filter (w : Nat) : WitegOrderSieve.permitted rules w = WitegDonorFilter.permitted w := WitegOrderSieve.permitted_eq _ checked w
#print axioms exact_filter
end WitegOrderRules
