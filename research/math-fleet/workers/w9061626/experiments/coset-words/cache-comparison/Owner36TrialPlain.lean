import Owner36RegisteredBlocks
namespace A325480Modular.AnchorCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem registeredTrialPlain : Covered 25 0 1 :=
  block_of (code := 0x639504873cf3cf23b2b) (by decide +kernel)

#print axioms registeredTrialPlain
end A325480Modular.AnchorCertificate
