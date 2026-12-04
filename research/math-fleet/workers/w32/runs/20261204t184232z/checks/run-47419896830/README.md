# Rejected research candidate — run47419896830

Source commit:cc74a77f0086dd60e6f2ac9a9389c03f4bf5e4f2.
Source SHA256:e040625dff2f47088d380d49efcbe5b26f01de1c4d89d95951c3ec3ec6e2f5b4.
Candidate declarations:149. Compiler exit:1. Acceptance:false.

Three compiler errors: missing Decidable(IsUnit d) in two generic theorem signatures, and premature pair-projection inference in a slicing injection. Six warnings: three letI style warnings, two unused DecidableEq section variables, and one generated incomplete-declaration warning downstream of the errors. These failures and their propagated disallowed axiom reports are retained in full. No part of this candidate supersedes the clean106-declaration receipt.

The next source explicitly adds the two decidability binders, types both projection maps before changing their inferred equations, follows the compiler's let syntax suggestion, and omits the two unused section variables. It also adds independently authored source for the next formalization stage; that source requires a new check.

Workflow:https://github.com/tharunekam/math-work/actions/runs/47419896830
Job:145345355176.
The archive retains the complete receipt, exact compiler command, toolchain versions and hashes, exit statuses, compiler messages, stderr, dependency build, and unabridged job log.
