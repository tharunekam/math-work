# Exact helper verification

This job compiles immutable research-helper snapshots on the pinned Lean4.33.1 and FormalConjectures commit. It does not run the official root submission checker and does not establish Erdős552(ii). The workflow only triggers on this worker branch and on changes to its sources or checker.

The manifest pins all source hashes in dependency order; the script verifies the runtime and every package commit, runs Lean sequentially, and records full diagnostics, exit codes, source hashes, and declared axiom dependencies. A clean result requires all printed axiom checks, only the standard allowed axioms, no proof placeholders, and no compiler warnings. Nonzero or timed-out module checks remain failures and are preserved.

The installer and action versions are reused from the existing pinned verification infrastructure. No submission-fork Actions configuration or main branch is changed.
