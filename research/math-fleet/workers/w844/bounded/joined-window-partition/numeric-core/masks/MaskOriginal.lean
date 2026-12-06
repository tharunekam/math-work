module
public import MaskData

@[expose] public section
namespace W844MaskAudit

set_option maxRecDepth 200000 in
theorem PLm_eq : PLm = posMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem NLm_eq : NLm = negMask 31110 175 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem RLm_eq : RLm = prior 31110 3 (primes 31110) := by decide +kernel
set_option maxRecDepth 200000 in
theorem MLm_eq : MLm = primesIn (primes 31110) 2343 := by decide +kernel

end W844MaskAudit

#print axioms W844MaskAudit.PLm_eq
#print axioms W844MaskAudit.NLm_eq
#print axioms W844MaskAudit.RLm_eq
#print axioms W844MaskAudit.MLm_eq
