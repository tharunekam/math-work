# Original H2 integration map

**Next narrow proof:** after Mesh completion/release and fresh ownership checks,
reserve only `bind-gpath11-to-original-heavy-supports`. The proposed adapter
takes the exact existing GPath11 endpoint as its sole donor premise and proves
the original sixteen-vertex mask/pivot conclusion for one of fourteen map rows.

This is read-only planning. No new proof source, claim, CI or continuation was started.

## Hypotheses consumed

| Original H2 condition | D1 four rows | GPath14 adapter | TenSupport59 |
|---|---|---|---|
| Nonnegative weights | Yes | Yes | Yes |
| Total mass one | Yes | Yes | Yes |
| Every independent original Finset has weight strictly below 2/5 | Yes | Yes | Yes |
| Original core has mass strictly above 1/2 | Yes | Yes | No |
| Four positive crown pairs: (0,1), (3,4), (1,6), (4,7) | No | No | No |
| Crown order: 0+2+4+7 ≤ 1+3+5+6 | No | No | No |
| 4 < 25 Q(w) | No | No | No |
| Universal complementary-cut lower bound | No | No | No |

“No” concerns application of these components, not global redundancy.
The unused hypotheses may still be needed to classify remaining supports.

Each route also requires its **own support-row condition**. None of the inspected
component endpoints proves that every H2 input satisfies one of those alternatives.

## D1 and TenSupport boundaries

D1's final source endpoint is
`E128Session82f0.FullExplicit.Baseline.Result.alternateHeavyRow` for rows
2,3,5,6, with maximal source masks 61439,63487,65023,65279.
It requires every positive source coordinate to lie in the chosen table mask.
The original `push_core_mass`, `push_zero_off_image`, independent-preimage
argument, fiber lift and rounding supply its exact original-graph conclusion.
The inspected ledger still labels full run48927245556 pending; this review does
not independently infer final acceptance.

`W160TenTables.mask_of_table` uses only nonnegativity, mass, strict independence,
a chosen row `k:Fin59` and its positive-support condition, but retains
`W160TenSupport.Target`. Completing the Fin10 theorem would remove Target, not
the support condition. The README's920 count is not a Lean universal-H2 cover
theorem in the inspected source.

## Exact GPath donor premise

Keep the entire printed type of `GPathReal.heavy_path_sparse_half` in
`integration-gpath11-fresh.input.log`. It has real Fin11 weights, nonnegativity,
mass one, and sixteen literal independent-set inequalities with masks:

`165,297,330,360,417,594,660,676,720,834,992,1029,1033,1034,1042,1044`.

Each bound is at most2/5. The additional hypothesis is
`1/2 ≤ w0+w1+w7+w9`. Its conclusion includes a dominated half of mass1/2,
`GPathReal.Extreme w h`, and `GPathReal.energy h ≤1/25`.
Do not replace this premise with an unrestricted Grötzsch theorem.

The fourteen map masks are:

`32638,32671,32719,32733,32750,32755,32764,49022,49055,49103,49117,49134,49139,49148`.

Their byte-exact JSON is `integration-gpath14-maps.input.json`:
SHA256 `6fca3c7e9354f19f1a932bdf22d43aa711d13a0d7f3ef29f884d28661280efd0`,
Git blob `660440cc674147df66677e102fcae076747508c9`.
It records original data commit `e41203431801f356936e160a5f8003df51e532ad`.

A bounded inspection of precisely these fourteen rows confirms that every
active core image lies in {0,1,7,9}, and every active noncore image lies outside.
Together with zero weight at inactive coordinates, pushed path mass therefore
equals original core mass. This inspection is not a Lean proof.

## Proposed conditional signature

`gActive` and `gImage` are proposed new names for these verbatim masks/maps,
using original labels inl p→p.val and inr q→8+q.val.
`GPath11Endpoint` below denotes exactly the complete printed donor type above.

```lean
-- Proposed interface only; no Lean file, theorem or claim is created here.
-- GPath11Endpoint is exactly the printed type of
-- GPathReal.heavy_path_sparse_half, preserved in integration-gpath11-fresh.input.log.
theorem mask_of_gpath_table
    (target : GPath11Endpoint)
    (k : Fin 14) (w : W160VegaRounding.V → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset W160VegaRounding.V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ W160VegaRounding.adj x y) →
      (∑ x ∈ I, w x) < 2/5)
    (hheavy : 1/2 < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i → gActive k i = true) :
    ∃ (I : Finset W160VegaRounding.V) (j : W160VegaRounding.V),
      j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy
        (W160VegaRounding.choose w I j) ≤ 1
```

Prove the14 finite edge-preservation facts, the path-image facts and the16
specific target-mask independence facts internally. They must not become
additional assumptions of this public interface.

For each target mask, use its positive-supported source preimage to derive
the required bound from the original strict independent-set hypothesis.
Apply the exact donor endpoint. Use `W160SupportLift.lift_half` on the source
relation restricted to positive endpoints, restore the original energy using
zero capacities off support, and finish with `W160VegaRounding.mask_of_half`.
The donor's Extreme field can remain unused without changing its premise.

## Source / verification boundary

The materialized final endpoint ZIP is from run47996453890, artifact16353412566,
SHA256 `3d5394c627a78739a5e10d96f5360a4684efb78258ba7ca9d5ec16d64c536131`.
It records91 successful final compiles and standard axioms, with18 preserved
GPHeavyPath warnings. The12 imported shard source/object chains and a current
strict external-kernel gate are not authenticated by this review.

The generated endpoint source SHA256 is
`72f7502bafab72344e6895a10eba948de49f230e0b5751c10b584f8dc589ab49`.
The ZIP prints its type but does not contain that source. The cached tree
identifies `grotzsch-heavy-path/graph.json` and `kernel/emit_real.py` at
`f3cf526450479c738223ebe74b4e9262641d5741`; no local blobs are available.
The no-fetch probe stopped there. After claim, retrieve only this small
definition/generator closure and bind graph, energy, mass and Extreme exactly.
The conditional adapter need not regenerate all727 donor proof leaves.

The existing generic sources are already materialized under
`verification/erdos128/session-82f0/inputs/inputs/`:

| Source | SHA256 |
|---|---|
| SupportLift.lean | 5fda7cf5fa8bbaa9d50169a65abb4fbb8d17e4f7c1704c1ebb7a516a0d2ea5fd |
| W160Mask.lean | 492602662f06ffc522a258291f1d08c9c26321271801fb4239c9ccc7222d0131 |
| Interpolation.lean | 8ae7eb6267b9283f69f35ee7a67e28c09682b2a2d76b816aef8046916fe05992 |

All source/data bindings and the pinned ledger/operations evidence are in the JSON review.

## Next composition and remaining work

With accepted D1 and the same single GPath11 donor premise, a small theorem
can close the original conclusion under:

```text
(∃ k ∈ {2,3,5,6}, positiveSupport(w) ⊆ D1Mask(k))
∨ (∃ r : Fin14, positiveSupport(w) ⊆ GPathMask(r)).
```

Supplying the source-accepted GPath endpoint removes that donor premise,
while retaining the support disjunction. A third59-container disjunct can be
added with explicit TenSupport.Target until the Fin10 proof is complete.

D0 through2/5 (starting from the newer7/18 rational band), D2 through2/5,
the Fin10/991+15 completion, other support classes and the full formal support
classification remain separate. The existing star region is a different
eleven-vertex donor, not GPath11.

## Ownership

The last materialized operations snapshot is revision6453 at
`d775f42aa3e5028bbd805393c6ccc67229dbf043`. Registered H2 belongs to
W9061605 / `vega16-kernel-dec08-c9e7`, generation3; stale expiry is not takeover
authorization. D1 is this session's offered generation2 helper; Mesh is a
separate narrow branch-ledger repair.

No GPath14 adapter claim is made here. Complete/release Mesh, refresh exact
operations/SWARM ownership, then atomically reserve the narrow new scope.
Proposed paths are `lemmas/E128Session82f0/GPathSupport/` and
`verification/erdos128/session-82f0/gpath-support/`. Neither is created here.

Preserve W9061604/W9061605/W160/W17/@AmfixXx/@sanchan credit.
