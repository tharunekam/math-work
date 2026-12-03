# A265733 H1: finite prime-count sieve

## Scope and current stage

Target: `oeis-a265733.R1.H1`, with theorem `OMA.solution : OMA.R_oeis_a265733_R1.H1`.

This is an isolated research and verification helper packet from session `54d670a7c259`. The default fleet owner is w07. The live w07 session is developing a different exact target, `oeis-a087597`. This packet does not acquire or impersonate that worker, mutate its branch or registry, or authorize an upstream submission. The exact H1 proof path had no matching proof in the direct Git/PR audit; the pending-path service returned 503, so its stale index is not treated as live filing-order clearance.

The ordinary finite argument and an independent arithmetic replay cover every length **4 through 719**, which is stronger than H1's conditional obligation on that interval. **Lean implementation is in progress. There is no official checker acceptance or upstream merge for this packet yet.**

The source OEIS entry already reports stronger finite numerical bounds. This contribution is a proposed Lean formalization of a known finite inequality, not a new proof of the full unbounded conjecture. The separate H2 tail is outside this packet.

## Argument

Write (R_n=1+10+\cdots+10^{n-1}). Any n-digit prime with at least n−1 copies of digit 1 is either (R_n) or

```text
R_n + (d - 1) * 10^i,   0 <= i < n,   d in {0,2,3,4,5,6,7,8,9}.
```

Let M be the product of **all 54 primes at most 251**, including 2 and 5:

```text
64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230
```

Every genuine prime under consideration is at least 1000 and is coprime to M. Counting the repunit unconditionally and counting every surviving changed-digit code, including codes with a leading zero, gives an upper bound for the original prime count. The finite certificate verifies that this upper bound is at most 4n at all 716 lengths.

The code-to-number map need not be injective: image cardinality is at most the number of codes. The strengthened sieve therefore requires no primality test on a 719-digit candidate.

## Independent review and a resolved error

An independent reviewer reconstructed every count with a separate modular-bitset method. All 716 lengths pass for the full primorial through 251. The tight case is n=528, where the upper bound is exactly 2112=4n. The length n=420 requires prime 251 when using consecutive prime cutoffs.

An initial proposed optimization omitted 2 and 5. Both the proof author and independent reviewer found it invalid at n=528: it gave 2114, exceeding 2112. That variant is rejected. The Lean implementation uses the full primorial including both primes.

## Source and attribution

- [OEIS A265733](https://oeis.org/A265733/internal).
- The accepted original statement has Git blob `b9c52701f2e2e3a2115724ef887cbef881409c39`.
- The merged prerequisite `reductions/oeis-a265733.R1.lean` has Git blob `98999fa5c80049f5c64c68126e25370ff4d65bf1` and landed through [upstream PR #175412](https://github.com/lefttosolve2/open-math-agents/pull/175412).
- The digit classification and image-cardinality proof are adapted from that existing reduction, with its credit preserved.
- The finite certificate CSV has SHA-256 `043a631e3b2eea596548aa5a99397bc38e90bebc3ac7c689e3ecc201b5d99974`. It includes first sufficient prime cutoffs and a separate 281-prime-cutoff replay; consult the independent review for the fixed-251 counts.

## Active implementation

The work is split into a symbolic Lean cardinality bound, a finite kernel-checked certificate, and an independent exact-statement/arithmetical review. The compiled dependency runtime has been tested with the actual pinned Lean 4.33.1 toolchain and Mathlib. The final candidate must pass the current unmodified official checker, exact target guard, axiom audit, and independent source review before it can be offered for a coordinated clean upstream batch.

Only a legitimately fenced publisher may record submission or acceptance. Before publication, recheck current upstream paths, prerequisite blobs, competing proof PRs and live ownership.
