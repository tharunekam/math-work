# Reusing the completed D1 full-threshold formalization for D2

Session: `sess-20261214-0605-46fb`. Read-only research on the shared E128 branch, performed while the local executor was offline. This note proposes reuse of an existing accepted modular architecture. It supplies no D2 certificate and records no new Lean execution.

## Main finding

The completed D1 implementation already formalized the full2/5 certificate through ordinary explicit leaf modules and small semantic branch proofs. It did **not** evaluate one giant `CheckTree` or accept a native/admitted whole-tree oracle. Its final root proof is a universal semantic core, obtained by combining separately checked leaves through `split_sound`.

The authenticated final result is run [48927245556](https://github.com/tharunekam/math-work/actions/runs/48927245556), activation `32d9304523068a7ce8befc6c5cf74dddf3ad68b6`, published source base `8760d5b203650dc2c82b91daa45cc6aacd47cc30`, locally derived source commit `7098ae7a2503e3ad94f5013b83c111c1f370e481`, tree `8b502ce5223ee1b289d637bf495dc88589c251d4`. The authenticated scope is original `SparseOn true (ImageRegion3)` at2/5 and original support rows2/3/5/6. It is not the distinct registered Erdos128 target or an upstream stock-format verdict.

The final authenticated receipt reports Lean4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Release. Its six final named theorem audits contain only `Classical.choice`, `Quot.sound`, and `propext`.

Primary evidence:

- `verification/erdos128/session-82f0/shards/full/receipts/48927245556/final/README.md`, blob `59e8574883cc99345efbd2f93103dd38d61eceb6`.
- The adjacent `authenticated-receipt.json`, blob `2140accda0577dc16599d9123ce30126accd5e54`.
- The adjacent `coverage-and-measured-footprint.json`, blob `5a9b1da1f53770cb595823452acff07a0aad6a84`.
- The adjacent `timing-and-object-profile.json`, blob `8a9bf53a374a9bdbe3d0c4704eda5b102e8bd4b9`.

## Exact source-reuse map

All paths below are in `tharunekam/math-work` on the E128 shared branch. The blob hashes bind the actual bytes inspected.

| Role | Path | Git blob |
|---|---|---|
| Complete explicit leaf generator | `verification/erdos128/session-82f0/review/generate_full_explicit_82f0.py` | `7614ad44174de54cbf74a9d3d2cf363e7b45873b` |
| In-checkout complete branch assembly generator | `verification/erdos128/session-82f0/review/generate_full_assembly_82f0.py` | `8a46d3a9648b2b34c41eadaf29b9eeb3d523bd8d` |
| Equivalent archive-reader assembly generator | `verification/erdos128/session-82f0/review/generate_full_assembly_archive_82f0.py` | `c4b0402388bb89c24eddd870ecde5af9a2570269` |
| Transparent workload assignment | `verification/erdos128/session-82f0/review/profile_full_explicit_82f0.py` | `333eb7e9ce0c2a0648a68df70f97a0677f7950d9` |
| Literal-system equality helper | `lemmas/E128Session82f0/FullExplicit/Support.lean` | `da9b4c30e0abe194925b4846cff41f21ae7cfffa` |
| Constant-size semantic split proof | `lemmas/E128Session82f0/FullExplicit/Assemble.lean` | `e0f75785715c805084139da6cd4be706dfc47508` |
| Full parallel-verification architecture | `verification/erdos128/session-82f0/shards/full/README.md` | `65c6544edd2c2fa2a8bc546dd9c955bbfc5545c0` |
| Frozen shard/final requests | `verification/erdos128/session-82f0/shards/full/build_requests.py` | `6e9a990dba783a465d5fe867c635992843b82c1a` |
| Workflow generator | `verification/erdos128/session-82f0/shards/full/build_workflow.py` | `dacccd261739c60879de1f3e35bbd8a7eeb8630d` |
| Final authenticated import assembly | `verification/erdos128/session-82f0/shards/full/assemble.py` | `346a097a9b6c9730e14f0b3df6138cc1ca12b574` |
| Object/receipt bundle validation | `verification/erdos128/session-82f0/shards/full/bundles.py` | `60e564109bf11c74dbc547036e8db8fef0708890` |
| Independent literal contracts | `verification/erdos128/session-82f0/shards/full/contracts/build_contracts.py` | `dbd087dd67181706b50b2f363a1773d1b9114885` |
| Source archive transport | `verification/erdos128/session-82f0/full-source/materialize.py` | `be29cfdc2027a8ce3db72e185827a81705f7e6f1` |
| Source transport documentation | `verification/erdos128/session-82f0/full-source/README.md` | `15ded984ca67b576d4eadc43ea1411dfe0b08412` |

The generators are D1-specific: their fixed packet hashes, dimension, base rows, namespace, labels, counts, and paths must be replaced in an owned D2 adaptation. Copying the generator unchanged would target the wrong domain.

## Leaf proof structure

Each full-threshold leaf has two systems. `system` is the real append chain starting from the domain base system and containing every actual signed branch. `literalSystem` caches the same integer row/beta data in literal finite tables. The source proves pointwise `rows_match` and `betas_match` with ordinary `decide +kernel`, then applies the small `system_ext` theorem to obtain exact structure equality.

The certificate data contains positive-denominator integer weights, ordinary facet-product terms, integer-square terms, feasible halves, and the exact capacity duals. Its theorem `literal_checked : CheckLeaf literalSystem d1Graph data` is proved by `decide +kernel`. The source transports that proof through `system_match` and exports:

```lean
theorem sound (w : W) (hw : ∀ i, 0 ≤ w i) (hs : system.Holds w) :
    Good d1Graph w :=
  leaf_sound system d1Graph data checked w hw hs
```

Thus the expensive computation sees simple literal tables. The bridge to the actual branch ancestry remains a separately checked equality, not a Python assertion or an extra caller hypothesis.

## How the complete tree is discharged

`FullExplicit.Assemble.split_sound` takes semantic proofs for `s.append a b` and `s.append (-a) (-b)`. It applies `le_total 0 (lin (affine40 a b) w)`, extends the current Holds proof with the selected signed row, and calls the corresponding child. The output contains only `s.Holds`, with neither branch condition escaping.

The assembly generator walks every internal source node once. A private theorem at that node calls `split_sound` with its exact two child theorems. It partitions the tree into subtrees with a configured maximum number of leaves (`--max-leaves`, default64, allowed1..128), then emits group `core` theorems and a final root `core`. The actual D1 plan had55 groups. Static coverage checks prove in Python that leaf IDs are contiguous and cover all1,694 exactly once and that all1,693 branch nodes are emitted; the emitted ordinary Lean terms independently prove the resulting semantic implication.

The final D1 donor theorem invokes `d1Sparse_of_core core`. D2 should use the new conditional `sparse_oriented_of_core` / `sparse_of_core` interface in `E128Session46fb.D2Domain`. This avoids constructing a giant dependent ProofTree value. The existing checked-tree endpoints remain useful as a separate route.

## Dimension13 to dimension14 and scaling

D1 used13 active coordinates,28 graph edges,20 independent-set rows plus one heavy row, and no orientation premise. Its accepted base system therefore has21 rows. D2 has14 coordinates,33 graph edges,21 independent-set rows, the selected core row, and the reflection orientation, giving23 rows. These are different domains; no D1 leaf certificate is automatically valid for D2.

The generic arithmetic scaling is unchanged: forty-scaled row normals, base residual `3200*den`, product factor25, square factor40000, and half-energy factor40000. The full matrix has196 entries instead of169. Product facet indices shift because there are14 coordinate facets, and all branch/path row offsets must follow the actual23-row D2 base.

The old full D1 generators assume every branch normal is a0/1 subset and every threshold is1/2. D2 search may eventually use signed-square or coordinate splits with other rational thresholds. A robust D2 generator should retain arbitrary exact integer normal a and rational b. Set q to the denominator of40b, use row q*a and beta40*q*b, with the opposite branch using their exact negatives. The current D2 emitter already divides row-dual coefficients by q and product multipliers by the two facet row scales, preserving the original rational polynomial. The append-chain assembly must use those same scaled rows and betas, so its literal-system equality remains exact.

## Parallel verification and authenticated assembly

The successful D1 plan assigned1,694 leaves to16 fixed shards,105 or106 per shard. Assignment was deterministic longest-first scheduling by a structural cost proxy. The old proxy sums169 residual-entry work,13*(21+depth)*dual-term work, and integer bit lengths; it is explicitly not a runtime predictor. Adapt its dimension/base-row factors for D2 and keep the resulting assignment frozen.

Each shard compiled the same13 foundation modules and its own leaves, then an independent literal contract. Every module and guard received synchronous strict compilation and a separate native kernel checker invocation. Named axiom audits covered selected declarations. Successful bundles exported source objects only; shard guard/audit objects were excluded from final imports to avoid reserved-name collisions.

The final job required all16 shards to succeed and authenticated artifact IDs, run/control/attempt identity, ZIP bounds, original compiler/kernel records, source bytes, and object bytes before importing anything. All13 shared objects were byte-identical across shards. The exact imported union contained1,707 objects. Final compilation covered55 branch groups, root assembly, the original transfer/result modules, and the independent final contract:59 new compile/kernel pairs. Imported objects were rehashed afterward.

The durable source archive contained1,750 generated files:1,694 leaves,55 groups,and one root, totaling18,967,957 source bytes. Because most generated modules were transported as an authenticated archive rather than thousands of checked-out files, `materialize.py` reconstructed a content-addressed local source commit with a precomputed exact tree. It did not mutate refs, indexes, or working source files. That source transport is optional for a smaller D2 packet; it is not a proof gate replacement.

## Actual measured costs

The authenticated complete-run coverage records1,977 strict/kernel pairs and5,136 named axiom targets. All final named targets had only the three allowed standard axioms.

| Measurement | Recorded D1 value |
|---|---:|
| Leaf strict compile range | 6.528725–27.972492 seconds |
| Leaf native kernel replay range | 4.625648–20.758672 seconds |
| Aggregate1,694 leaf compile time | 25,279.350006 seconds |
| Aggregate1,694 leaf kernel time | 21,561.096404 seconds |
| Largest compile command across all shards, including guards | 529.029219 seconds |
| Final59-module driver wall time | 692.062644 seconds |
| Final root Assembly compile/kernel | 5.226043 /6.829967 seconds |
| Serialized unique imported object bytes | 2,076,473,976 |
| Largest single leaf object | 1,759,168 bytes |
| Total compressed shard object ZIP bytes | 518,456,091 |

Parallel command sums are not wall time. Serialized objects are not peak memory measurements. These D1 results establish a working architecture, not a guaranteed D2 time or RAM bound. The larger literal guard cost also favors keeping shard contracts bounded rather than concentrating every leaf in one guard.

## Recommended D2 implementation sequence

1. Complete and independently replay the exact full D2 q-packet, including reflection orientation metadata and full signed split coverage.
2. Extend the existing D2 leaf emitter to emit the actual appended system plus a literal cached system and kernel-checked equality. Keep graph14 and baseSystem23 from the accepted D2Domain module.
3. Add the small owned `system_ext` and `split_sound` helpers, preserving original attribution. Generate named leaf `checked`/`sound` declarations and ordinary branch groups.
4. Freeze a deterministic leaf partition, exact source manifest, literal contracts, and existing strict toolchain/axiom policy. Verify leaves in bounded parallel shards.
5. Authenticate the object union, compile branch groups and root semantic core, and invoke `D2Domain.sparse_of_core`. Then apply the existing original two-row transfer, with a fresh literal endpoint contract.

All remaining conditional premises must be discharged by actual named leaf proofs and branch assembly. No `sorry`, `admit`, extra axiom, native decision oracle, or external branch assumption is introduced by this plan.
