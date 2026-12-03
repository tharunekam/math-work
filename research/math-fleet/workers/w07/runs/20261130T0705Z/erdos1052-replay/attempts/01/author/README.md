# Balanced-support replay: exact R47.H1 candidate

This package contains a complete Lean candidate for
`Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1` in
[`tharunekam/open-math-agents`](https://github.com/tharunekam/open-math-agents).

The unchanged official static linter passes, and the independent actual-source review passes all 28 mathematical, source and scope checks. **Actual hosted Lean compilation, the exact statement guard, and the axiom audit remain pending.** The frozen source has been published for that check at [commit `2d4dfef81a3bc2e9c390f38cfac162f1219aac80`](https://github.com/tharunekam/open-math-agents/commit/2d4dfef81a3bc2e9c390f38cfac162f1219aac80).

The submission proves the conditional replay theorem. H3 of the same reduction remains open; this package does not claim that the immediate parent or Erdős problem 1052 is solved.

## Frozen identities

| Item | Identity |
| --- | --- |
| Candidate | `proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1.lean` |
| Candidate bytes | 8,128 |
| Candidate SHA256 | `c9ce81b881fcdf93bc31b14c0e5eb9eef86ae6d61d00e907ac3f9e34c061718d` |
| Candidate Git blob | `c167ebeab306d12d3fe88a58c8671a7fe8a79e9a` |
| Registered reduction Git blob | `39c3b79102e2499a996e5e54c6b69e6782e95088` |
| Latest independently admitted main | `9bd5362d2209b85a33059824a7fcdfd1e1b5a178` |
| Mathlib API pin | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Official checker pin | `e191f84ed55c2358d609a1160837cbc1397e06bd` |

The registered reduction was initially fetched at main `56874291a02b0ae0984d9e390993087dd65f5ea4`; complete main-delta checks establish that its bytes are unchanged at the admitted main above. The local source snapshot, metadata and independent review preserve both provenance and exact content hashes.

## What the proof establishes

Suppose a positive natural `x`, a natural `D`, and a finite set `S` of primes greater than 2 satisfy

`x · ∏ p ∈ S, (p+1) = D · ∏ p ∈ S, p`,

and no member of `S` divides `D`. The initial natural threshold `L` must be strictly greater than every member of `S`, exactly as the registered premise requires. The registered algorithm selects the largest prime factor of the current numerator that does not divide `D`, provided that it is below the current threshold, then replaces the numerator by its sum with the natural quotient by that prime.

The proof identifies that selected prime with the largest remaining support element, proves the division exact, and preserves the product balance on the erased support. Finite-set erase induction then proves both registered conclusions: the numerator is strictly below `D` before `S.card` steps, and equals `D` at every later step. The empty support, every initial threshold satisfying the registered premise, iteration zero and the exact stopping boundary are included.

`ARGUMENT.md` explains every step and the useful example `D=8, x=5, S={3,5}`. That example also shows why the proof uses subset inclusion and maximal-element membership instead of incorrectly identifying the entire support with the current prime-factor set.

## Package contents

| File or directory | Purpose |
| --- | --- |
| `proofs/` | Exact candidate, with the single registered import and `OMA.solution : ...H1` |
| `ARGUMENT.md` | Ordinary argument, boundary cases, source credit and remaining scope |
| `METADATA.json` | Authoring snapshot, exact source identities, lease and runtime pins |
| `LINT.json` | Original static-lint receipt bound to the frozen proof, linter and catalog |
| `check_source.py` | Portable source-identity check and unchanged-linter invocation |
| `SELF_CHECK.json` | Successful output of that reproducible source check |
| `reviews/SOURCE_REVIEW.json` | Independent 28-check actual-source review, with runtime explicitly pending |
| `sources/` | Exact registered reduction and credited selected-repository snapshots, plus the immutable API-source manifest |
| `revisions/prepublication-d5fe9c5f/` | Earlier unpublished entrance draft; never submitted to a runtime check |

The only change from the earlier draft was to make the final quantified goal explicit before introducing variables. Its mathematical body was unchanged. The current frozen source is the one identified in the table above.

## Reproduce the source check

With a checkout of the selected repository available, run from this package:

```bash
python3 -I check_source.py --repo /path/to/open-math-agents
```

The script requires an explicit repository path. It verifies the actual candidate SHA256, exact registered source blob, sole import, exact solution type, credited source blobs, and unchanged linter digest. It reconstructs a temporary lint tree from the frozen bytes and calls the repository's original linter. No distributed symlink or workspace-specific default is required.

This command checks source identity and static admissibility. Acceptance still requires the official hosted compiler, statement guard and axiom audit. Their outcome must be bound to the same candidate hash before it is recorded as an accepted proof.

## Credit

The coprime-product pattern is adapted from the existing R47.H2 proof by `@quenzburn`; the odd-prime successor argument follows the selected repository's R5.H2.R2.H1.R1 reduction. Both sources are linked and hash-bound in `ARGUMENT.md` and preserved under `sources/`. The candidate proves its own helper lemmas and does not apply either source's conclusion. Pinned Mathlib API sources and their immutable URLs are recorded in `sources/API_MANIFEST.json`.
