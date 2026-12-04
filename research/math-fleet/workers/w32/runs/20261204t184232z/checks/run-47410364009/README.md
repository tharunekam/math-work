# Clean research verification: 64 declarations

Source commit: `1c5077306cadd1a37c3a11f11664e91a77b4cb8e`.
Workflow: https://github.com/tharunekam/math-work/actions/runs/47410364009
Source SHA-256: `298aa343a04ff223a6d8cc7740298843547b09446834f252ec12103fb8de0c4f`.

All 64 named declarations compiled successfully with exit status zero, zero warnings, and empty stderr. All axiom reports contain only propext, Classical.choice, and Quot.sound. The exact command, Lean version, compiler digest, Formal Conjectures and Mathlib pins, source digest, complete JSON diagnostics, dependency build output, and full timestamped job log are preserved beside this record.

The newly verified cardinality formulas hold for every m,s in the natural numbers, including zero: both the literal block and its real translate have m*s^2 points. Under1<=s and4<=m*s, the formal obstruction is m*|Q|<=4*|crossDistanceSet(Q,Q+t)|. All Euclidean geometry uses the canonical Erdos661.crossDistanceSet definition.

This is a research-helper verification, not a completed root proof. Erdos661.erdos_661 still has one explicit proof hole in its separate pending file. The official submission checker was not run, no upstream submission is justified by these helper results, and no root solution or merge is claimed.

Compiler payloads are extracted without the workflow's display-separator newline. In particular, lean-stderr.log and compile-console.log are genuinely empty files. The original complete job.log preserves the unedited transport text.
