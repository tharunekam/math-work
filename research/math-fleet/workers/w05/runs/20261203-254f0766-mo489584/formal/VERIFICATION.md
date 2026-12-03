# Maximum-principle kernel verification

The complete file `MaximumPrincipleMinimal.lean` exited **0** under the pinned
Lean 4.33.1 compiler. Its final theorem,
`OMA.CoinMaximum489584.distinct_subset_sums_of_unbounded_length`, depends only
on `propext`, `Classical.choice`, and `Quot.sound`. The score-maximum and
simultaneous-coin-containment theorems were independently printed with the same
allowed axiom set. No `sorryAx` occurs in the successful log.

Verified source SHA256:

`ed15b98062bef682f98ed89620af32be8c4991e80f2f112c0375ab2bca325c21`

Full receipt: `maximum-principle.minimal.receipt.json`.
Successful compiler log: `maximum-principle.minimal.fix.log`.

## What the checked file proves

1. For `g_L(n)=L f(n)−n`, a comparison bound from a denomination b>L gives the
   explicit negative-score cutoff `b*(L*(b−1)+1)` and a global maximum.
2. At a maximum N, each permissible positive coin step satisfies
   `f(N−s)+1=f(N)`.
3. Under UniqueSSR, one shortest representation of N contains every coin s≤N.
4. Unbounded shortest lengths force score maxima arbitrarily far out.
5. Every finite set of coins then occurs inside one shortest representation.
6. Consequently all finite subset sums are distinct.

The final implication explicitly assumes **unbounded shortest lengths**. It
does not derive that property from the root's unbounded denomination gaps.
That missing bridge remains unresolved in this work.

## Exact relation to upstream definitions

The verified file copies the upstream `IsRep` and `UniqueSSR` definitions
verbatim, including their namespace, from the pinned statement file. It does
not copy or use the statement's unproved `main` theorem. Its entire auxiliary
proof body is identical to the body in `MaximumPrinciple.lean`, whose canonical
header imports `OMAStatements.S_mo_489584`.

The focused file uses eleven explicit imports instead of the umbrella
`Mathlib` import. This resolved severe import I/O: the first focused run
reported 50.1 seconds for imports, while the corrected run reported 31.7 seconds.
The successful proof's actual elaboration and kernel checks then completed
without errors. Earlier full-import attempts and their timeouts are preserved
in `maximum-principle.receipt.json`; they are not reported as successful runs.

The direct invocation uses exactly the package revisions in the FC manifest.
All nine package heads were checked against that manifest before constructing
`lean-runtime/run-lean-readonly`; the path and pin record is
`lean-runtime/manual-lean-path.json`. The wrapper holds the common shared flock
for the whole process using `bwrap --sync-fd 8` and mounts the filesystem
read-only except for private temporary storage.

## Scope limits

This is a genuine kernel check of an auxiliary mathematical bridge. It is not
a `tools/check.sh` acceptance for MO 489584, not an upstream submission, and
not a proof of the root theorem. The root already has three registered
reductions, so this work is retained as research toward its full solution.
