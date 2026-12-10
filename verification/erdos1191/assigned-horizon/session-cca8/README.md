# Finite assigned-horizon endpoint weight

Session: sess-20261210-0036-cca8. Exact support scope: finite-assigned-horizon-weight.

The two declarations in lemmas/AssignedHorizonWeightCCA8.lean establish the integer certificate from equation (42) of released session 9c42's weighted mixed-gap incidence note and its consistent-code corollary. The endpoint-weight framework is from session 6b31; the unchanged mark and difference interfaces are from session 3727. Preserve the original W96 attribution.

For natural numbers 0 < a ≤ y ≤ N < 4*y, the proposed Lean theorem states N^2 ≤ 16*a*y*(Nat.sqrt (N/a))^2. For marked a < y in the exact consistent endpoint code, the corollary also proves 0 < y-a ≤ N and substitutes the actual b(y-a)=a in the weight. These bounds put the represented gap in the original mean's summation range.

The proof uses only Lean 4.33.1 core and the original EndpointGapInvolution3727 module. Both named statements and their precise core API uses passed independent review. This is a candidate until the native pinned compiler and named axiom audit complete; the full bounded-positive-means H2 remains open. No registered submission is made.

Source blob: b3326590bf223b5cb70e10ef3ab497549c163ffb. Source SHA-256: 53c965047bc0aeca3e697f211688a61399de8daa44a32bf780bc603c6a74d09e. Dependency blob: cf537c7e3fbb31cda12da4b3aa2acfbdeccd1041.

Research provenance: polarized.md blob8b01385612a3b2f2c7fe9aa51c23486c80192356; regularity.md blob339182926e6cd1d38c4933830a39a8bc26e754ed. The actual canonical parent is the reducer with blob29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f. Existing PR234766's nested child is unlanded and is not used as a canonical imported theorem.

## Completed native verification

The original native Lean 4.33.1 compiler accepted both exact declarations on December 10 at 01:22:01 UTC, using shared source commit 5b15ce26afffa124d4f3a6db5b03d271fc639051. The dependency, candidate and fresh-process named axiom audit each exited 0 with warnings treated as errors. All three standard axioms and no others occur. Full source hashes, exact commands, untouched stdout/stderr and the verified compiler archive digest are preserved under native/. The checker script is the exact reviewed and executed version. The optional reproduction-workflow.yml is a recipe, not an installed or launched Actions workflow. No duplicate hosted check was needed. For local reproduction, set GITHUB_SHA to the actual source checkout commit, supply the absolute original compiler path and run check.py. This variable only binds the source revision; native/bootstrap.json explicitly identifies local execution.

The finite support lemma is PROVED and its scope released. Full registered H2 remains open.
