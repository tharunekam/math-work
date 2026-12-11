# Internal supplier subtrees and exact vertex ranks

Session `sess-20261211-2242-f2f3`.

This packet extends the existing 788f OrdinaryForest and Reached definitions.
It neither redeclares those types nor assumes the desired subtree cancellation.
Original forest machinery is unchanged; the underlying rank argument is W154's.

## New constructor

Subtree.lean constructs the descendants of any v in the original forest,
including an internal vertex. Its root list is exactly [v], its children are
unchanged, and its vertices are the original list filtered by actual reachability.
The proof establishes the supplier permutation from exact membership and Nodup,
then inherits all local factorizations and positivity data. Subset, Nodup, root
membership, child equality and the descendant≤root bound are exported.

The generic constructor explicitly requires decreasing child edges. That premise
is necessary: the original OrdinaryForest fields permit the self-cycle
vertices=[1], roots=[], children(1)=[1], bin(1)=1, val(1)=0. The new helper proves
all edges decrease when all vertices exceed1; the application below derives that
condition from its Euler cap rather than silently adding it.

## Euler and rank application

ForestRanks.lean proves a cleared Euler-product comparison for every filtered
sublist and transfers a strict Euler cap to that sublist. The existing
single-factor estimate implies every vertex v exceeds X whenever

```
X * eulerNum F.vertices < (X+1) * F.vertices.prod.
```

With X=2^L this excludes vertex1 and supplies actual edge descent. Specialize
to a free forest whose valuation function is identically0. The original
forestCancellation theorem applied to the newly constructed subtree T_v gives

```
v * eulerNum T_v.vertices = 2^K * T_v.vertices.prod,
K = (T_v.vertices.map bin).sum.
```

Strict Euler numerator growth and the inherited global cap then give

```
L < K
2^(2*L+(K-L)) < v*(2^L+1).
```

These are the actual positive-rank and per-vertex size premises used by the
already verified quadratic product packet. The final capped_forest_rank theorem
requires only the original free OrdinaryForest, Nodup, L, its displayed strict
global cap, and v's membership. It adds no separate acyclicity premise.

## Source and verification policy

Seven original forest modules are extracted byte-for-byte from pinned Git
commit ecb46f80b722ea2af2e1fceeb1e2f876ef22bc51. Their exact paths, blobs,
SHA256 values and clean strict compile commands are in dependency-manifest.json.
The chain uses shipped Init/Std, beginning with SplitForestDyadic's original Std
import. Earlier ledger shorthand calling that chain Init-only is corrected here;
no Mathlib or substitute foundational file is used. Original performance options
in the dependency remain unchanged. Both new source files compile cleanly with
Lean4.33.1, synchronous elaboration and warnings as errors. Independent kernel,
expected-type and axiom verification is recorded separately when completed.

The first eight numerical modules and both earlier verification packets remain
unchanged. The source-level obligations still open after this bridge are the
finite topological mass telescope, the exact free-component Euler normalization,
and the actual unitary-perfect instantiation. This packet does not establish
those hypotheses, a registered leaf, the original root, or leaderboard credit.

## Completed independent check

The final frozen receipt is
`run-20261211-f2f3-final/receipt.json`, SHA256
`23dc18c26e089c8c4d03eb029bbfb5041a4af2328f733f04fb704c49d2fc087a`.
It binds published input35940d380583531d448428c8a8883469763b6f9f. All nine
fresh strict compiles, nine separate module kernel replays, 21 explicit new
interfaces, 39 standard-axiom audits, and the audit-module replay passed.
The independent review digest is
`f23bc8ddc3ccc30fe5a18b5cb5d26666694bbdf3b46a6944d19b2abfd2ba3cf3`.
Root independently rehashed every command stream and confirmed all exit codes
and permitted axiom sets. Seven original modules match both input and claim
commits exactly; the previous rank/product receipts remain unchanged.

The first evidence run correctly rejected a computable example that referenced
the noncomputable subtree. That audit-only failure and prior plan are preserved
in `run-20261211-f2f3`. Adding a noncomputable section to the audit did not change
any proof source or expected type. The final full replay passed cleanly.

Session08fc owns normalization, mass and supplier application. Our completed
interfaces and MASS-HANDOFF.md are available to that session; no overlapping
claim is taken. Both f2f3 bridge claims are released after durable final readback.
