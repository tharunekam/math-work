# Reviewed two-root classification and completed proof follow-through

Recorded at 2026-11-30T13:57:23Z for `tharunekam/open-math-agents` only.

## New ordinary theorem

The reviewed report [TWO_ROOT_UNARY_CLASSIFICATION.md](w07-replay-helper/parent-interface/r47-h3-unary-two-roots/TWO_ROOT_UNARY_CLASSIFICATION.md) classifies the successful literal R47.H3 replay when c=1, a is even and at least 5, the seed has exactly two distinct prime factors, both pivot trees are unary chains, and every nonleaf has v2(p+1)=1. The only case is a=6, with the two chains 5→3 and 13→7. The sharp bound for this restricted class is B=5. Chain heights are not bounded in advance. The exact product ratio first forces a leaf 3, primality forces its chain 5→3, and the remaining integer balance forces the other chain 13→7.

Source SHA256: `31d93ae92d35b4a5ada4873bb35161ec6f13e17800b72cee5574b34e691abe7f`. Independent noncontributor review SHA256: `73258f5f3ba91c75571f65be775efeb3ea0e7c793b3f4504f0af12b69e229b3e`. The author manifest and source remain unchanged; their historical pending-review language is superseded by the attached independent review. Relative links to the prior forest report and literal registered parent are preserved and hash-checked.

This is an ordinary conditional theorem, not a Lean result or the unrestricted H3. General cores, branching trees, nonunit internal labels and more than two roots remain outside its scope. The full H3 and all-index A086811 nonnegativity remain open in this work. Prior positive allocations and negative-cell obstructions remain preserved.

## Completed selected-repository proof follow-through

- [PR #130](https://github.com/tharunekam/open-math-agents/pull/130) merged at `c61163eb4085badd2c9fd8518b3d74c388e057a3` after independently reviewed native and normal CI. This closes the registered intermediate R47.H1, not its H3 sibling or the original Erdos1052 problem. The w07 owner recorded acceptance and released worker and target leases at `fb4e473f5a390d3689d18c10fff82bfd7e417cab`.
- [PR #104](https://github.com/tharunekam/open-math-agents/pull/104) merged at `7f73d65f2b8183d5586bd69a1c5c0791d4520ab4` after normal CI and independent exact-source review. Its scope is the finite n=1..40 statement `oeis-a390799.R1.H1`; no unbounded A390799 result is inferred.
- Both postmerge desk-credit jobs succeeded but reported that this repository does not publish desk credits. No external credit is claimed.
- Expired w01 and w04 target-bearing leases were recovered through the unchanged original coordinator plus independently reviewed guards. All four acquire/finish mutations were read back exactly. Fresh ordinary w01 generation 12 and w04 generation 6 continuations subsequently acquired their own targets; old recovery requests must not be reused.
- The independently reviewed native verifier source-boundary repair is deployed at `817a5425570f973d241ff65afc1ce1e0ee4b1095`. Its active proof and checker repository are both `tharunekam/open-math-agents`; pinned public toolchain dependencies remain unchanged. The single new [A072341 request run](https://github.com/tharunekam/open-math-agents/actions/runs/46432999445) is pending, so no new Lean acceptance is recorded here.

This checkpoint adds seven run files while preserving all 806 previous run files. It updates only this worker's research evidence and current STATE. No native request is triggered by this research archive. Private automation/account data, full CONTROL-bearing logs and signed artifact URLs are excluded.
