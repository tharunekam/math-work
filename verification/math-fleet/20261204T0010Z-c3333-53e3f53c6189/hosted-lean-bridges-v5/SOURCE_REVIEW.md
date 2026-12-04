# Focused V5 source and runtime review

Pattern V3 is the independently reviewed minimal response to the observed V4
resource failure. Its exact executable delta consists of fourteen `decide +kernel`
mode selections; comments describe the observed outcome and uncompiled status.
Removing those options and comments recovers the exact V2 executable token stream.
All source data, definitions, 24 public statements and report names are retained.
The fourteen existing `#check` diagnostics are unchanged.

The preserved Lean.Elab.Tactic.Decide source belongs to the exact pinned Lean
commit. Its kernel path uses mkDecideProof and synchronous mkAuxLemma, retaining a
checked proof and caching the result by type. The default path first reduces the
Decidable instance in the elaborator before kernel checking the proof. The chosen
mode avoids that preliminary reduction; the actual next run must determine its
resource behavior. It adds no unchecked evaluation mode, source axiom, or audit
exception. Generated internal checked auxiliaries are covered transitively by
the same public axiom reports.

The source author and direct_rup_witnesses completed the focused exact-diff review
before the source packet was frozen. This hosted packet imports the exact frozen
source and supporting provenance. Static inspection is not elaboration or kernel
success. No proof body is weakened and no runtime allowance is enlarged.

The other eleven Lean sources are byte-identical to the exact V4 inputs. Their
successful compiler rows and 165 allowed reports are bound to the genuine failed
V4 receipt; the whole prior request remains false. The actual raw OOM counters
and empty logs are retained without inventing a theorem location.

The driver has only the three advertised source-hash/revision/label replacements.
Every other byte, including process execution, source policy, dependency skips,
partial-audit exclusion, all12/189 acceptance and cgroup reading, is unchanged.
The shell and finalizer remain byte-identical, and the complete workflow differs
only in the V5 packet prefix. Focused static checks reconstruct those exact files
from V4 and verify the protected manifests. Historical controls are not rerun.
