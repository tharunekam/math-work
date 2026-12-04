# Clean research verification: run 47437038845

Source commit: 776235f39a0e1f73c5b2db32692bd008530c8a6d
Source SHA256: 9d1af5c1c225ab1f7ce1eebc76d1074a058fd496764a86c1b6f777e2809a0385
Run: https://github.com/tharunekam/math-work/actions/runs/47437038845
Job: 145404747493; run 19, attempt 1.

All 243 named declarations match the exact manifest and pass the kernel and allowed-axioms audit. Both exit codes are zero. The compiler emitted 486 information records (one type and one axiom report per declaration), zero warnings, zero errors, and zero stderr bytes. All reported axiom sets are contained in {propext, Classical.choice, Quot.sound}.

The last five declarations establish attainment of the natural minimum, trimming oversized disjoint colors, monotonicity, comparison of the Erdős scale on bounded capacity windows, and the exact all-cardinality equivalence Fleet661.erdos661_iff_bounded_capacity_windows. Its left side is the original planar little-o proposition. Its right side is a still-unsatisfied geometric construction obligation; no implication without this assumption is claimed.

Command: `lake env lean --json -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxHeartbeats=2000000 -DmaxRecDepth=2000 Erdos661HelpersAudit.lean`

Dependency command: `lake -v build FormalConjectures/ErdosProblems/661.lean`

Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release). Compiler SHA256: e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550. Formal Conjectures: 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474. Dependency manifest SHA256: c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9. Audit file SHA256: e298d41fa7045f3a926b15d1701681e3ea7e5a7d3b7733ab547425a98c5c74af.

This directory archives the raw complete public job log and full research compiler stdout, exact compiler command, stderr, exit statuses, receipt, audited source and declaration manifest. The dependency build and cache text files are explicitly tails printed by the workflow, not complete build/cache transcripts. GitHub artifact ID 15893833968, digest sha256:1659649c8f394a3f715dd789e5c0ba65afcaa1735c2b99036844db378bf61357, contains the original Actions artifacts. A Node runtime deprecation warning in the runner's post-job maintenance is separate from the verified zero-warning Lean output.

Root status remains IN_PROGRESS; one explicit pending proof hole; no official exact-root check and no proof submission.
