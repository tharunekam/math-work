# Independent review of normalized growth

**PASS for the five reviewed source files. Lean replay is pending.** The eight statements match their independent guards. The strongest conclusion is $(k+1)h_3(k)+k\le k h_3(k+1)$ for every natural $k\ge2$. This is a private research-helper handoff.

## Mathematics and endpoint cases

- The accepted H1 proof supplies attainment and positive-index monotonicity. For a finite triangle-free graph with chromatic number $q\ge k\ge1$, relabelling its vertices gives $h_3(k)\le h_3(q)\le |V|$.
- Reintroducing an independent set uses one new colour, including when the complement is empty. In a triangle-free graph requiring at least $k+1$ colours, deletion therefore leaves at least $h_3(k)$ vertices for $k\ge1$. Summing over all $k+1$ colour classes gives the weaker normalized inequality. Empty classes contribute zero to the partition.
- The open neighbourhood of a vertex $v$ is independent. Deleting it leaves chromatic number at least $k$ and isolates $v$. For $k\ge2$, a colouring of the remainder with $k-1$ colours extends over $v$. This includes $k=2$, when exactly one colour is available. At $k=1$, the closed neighbourhood of an endpoint of a single edge is the whole graph. Since $h_3(1)=1$ and $h_3(2)=2$, the stronger inequality at that index would require $3\le2$.
- In a graph attaining $n=h_3(k+1)$, the set $T=V\setminus N[v]$ is proper and has at least $h_3(k)$ vertices. Minimality makes every proper induced subgraph $k$-colourable. Each of the $k$ colour classes in $T$ remains independent after adding $v$. Summing their deletion bounds gives $k(h_3(k)+1)+|T|\le kn$. The separate proper-subgraph lemma also covers $k=0$, when the proper subset of a one-vertex graph is empty.

## Lean source and replay

I checked the pinned definitions for chromatic comparisons, neighbourhoods, induced copies, finite subtypes and fibre counts. I recomputed the Git blob IDs, byte sizes and SHA-256 values for the manifest, the frozen adapter digest and the three assembled Lean input digests. The exact H1 bytes precede the aliases in the same module and the independent guard file follows the helper. Each namespace contains eight theorems, with sixteen distinct axiom directives.

The revised gate binds both result and provenance to the executing commit, run ID and attempt. It requires zero exits for both Lean invocations and reparses each whole-line axiom report against the frozen allowlist. The preflight distinguishes the historical 30 synthetic rejection cases from six identity-only cases for this driver. The workflow uploads evidence before the final gate. Acceptance requires the successful gate on the identified owner job and agreement with the reviewed workflow and driver hashes.

The workflow limits the trigger to the owner worker branch and paths, uses read-only repository permissions and shares the existing w02 concurrency group. It fetches public build dependencies separately and saves the dependency cache before compiling the submission. Its evidence artifact includes proof source and inherits owner-repository access. This review made no remote writes and launched no jobs.

Real replay still has to resolve the same-file aliases, dependent subtype casts and colourings, the local neighbour-set instance and the finite sums under the pinned compiler. Each Lean invocation has a 1,200-second limit. The handoff leaves the active w02 lease with its current owner and makes no catalog-closure claim.

## Exact source manifest

| File | SHA-256 |
|---|---|
| math-fleet-w02-normalized-closed.yml | `77d06efc32c147436e7088e327ce9bbacc47cc3614778aba547259f050484660` |
| AcceptedBounds.append.lean | `419731a87f71252f635b1cd27e80fe3d4df570c55e49d97ec0ecb3e03196573e` |
| Erdos1013NormalizedClosed.lean | `a816b019104bd8b843708fe0627641440c1cbe696abec32d8d660cd7e864a663` |
| IndependentGuards.lean | `c961e4ad309086e31abb3fdfcd581d78a98904e2adfdff1ca3da3181ad0aed6d` |
| verify.py | `4f79f0f0c0afac04b44250c6ebc8c0166ae446e47d4d751ba551ee8e9f0d4a2d` |

The JSON report contains repository-relative paths, Git blob IDs, sizes and replay digests.
