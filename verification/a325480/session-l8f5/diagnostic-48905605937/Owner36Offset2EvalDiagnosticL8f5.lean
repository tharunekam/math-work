import Owner36Adaptive25G00Data
import Owner36LookupBlocks

/-!
Diagnostic evaluation only. The printed Boolean is not a Lean proof or an
acceptance receipt; no native_decide theorem or axiom is introduced. Run
separately so native-code availability does not mask the kernel diagnostic.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace A325480Modular.AnchorCertificate.Offset2EvalDiagnosticL8f5

local instance : LookupSource :=
  ⟨Owner36Adaptive25G00.Owner36FullChecks.packedOracle,
   Owner36Adaptive25G00.Owner36FullChecks.allAuthentic⟩

#eval checkBlock 25 2 3 0x1dfdbedbffbedbedb7ff7f3a9ffffffffff7dbedf7ffffffffe97efffbedbeff6fb6fffdffffd4ffffffffefbffb6db7ffffffff49fdfffff7fb6fffdf7ffefffffba69fffffffedf7fffff7ffffffffe9527bf77fffffb7dbfdb7fbfeefffff3498a4a69299293fffd7fbedb6db6db6ffffe3d209

end A325480Modular.AnchorCertificate.Offset2EvalDiagnosticL8f5
