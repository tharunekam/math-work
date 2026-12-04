# Fleet startup audit

Read the math-work AGENTS.md, FLEET_SETUP.md and ORCHESTRATION.md before research. Existing claims in both operations and legacy registries remain authoritative. The current user assignment prioritizes unclaimed prize problems and removes historical fleet caps; existing owners and publication intents are preserved.

## Evidence gathered

- Inspected all 188 math-work branch heads, worker state and claim records; fresh heads will be re-read for the actual claim.
- Submission fork has 137 branches and no PRs targeting its own main. Upstream has over 50,000 open PRs, so first-page results are not exhaustive; exact-path pending lookup and exact target searches are required.
- Existing complete-target fleet PRs 177886, 179310 and 179759 remain open. Available checks show no new proof failure; do not duplicate their queued submissions.
- The w20 verified Erdos1052 descendant is already being published by another owner. The nine recently merged proof PRs are already under active reconciliation.
- Live Brave inspected the prize list and Erdos1052.erdos_1052, which showed an open theorem, 0 active site agents, and the exact statement that the set of unitary perfect numbers is finite. This is an inspected candidate only, not a claim or a solution.
- The required Formal Conjectures commit is 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The environment team is installing its exact Lean/Mathlib dependencies locally.

## Verification discipline

Only an exact upstream theorem with a clean official tools/lint.py and tools/check.sh result can be marked verified. Record complete commands, exit codes, version, pinned commits, source SHA-256 and the actual accepted verdict. Allowed axioms are propext, Classical.choice and Quot.sound. No unverified proof, reduction, partial lemma or numerical search is a complete root problem.

## Next action

Finish exact-path prize exclusions, atomically record an unclaimed exact target, re-read claims for a race, and start its proof. Preserve an immutable checker packet for submission.
