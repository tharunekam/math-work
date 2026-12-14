# Original Fin10 donor continuation — session 3kmy

Session: `sess-20261214-0602-3kmy`.
Shared branch: `swarm/problem-Erdos128.erdos_128` in `tharunekam/math-work`.

## Exact scope

The owned endpoint is `W160OriginalEvidence.ten_class_sparse_half`: every nonnegative weighting of the original seventeen-edge graph on `Fin 10`, with total mass one and every independent Boolean subset of mass at most `2/5`, has a dominated nonnegative weighting of total mass `1/2` and ordered edge energy at most `1/25`.

The second endpoint supplies this actual theorem to the original `W160TenTables.mask_of_table`, for each `k : Fin 59`. Its positive-weight support-containment premise remains explicit. This is not a theorem covering all sixteen-vertex weightings, the registered sixteen-vertex H2 problem, or the Erdős 128 root.

The branch ledger owns three obligations: `fin10_geometry_closure_3kmy`, `fin10_sparse_half_endpoint_3kmy`, and `fin10_59_support_lift_3kmy`. The separate GPath, generic GPath semantics, D0 and D2 owners are unchanged. Preserve all original W160, W9061605, W9061604, W17, graph and certificate authorship.

## Source layout

- `lemmas/E128Session3kmy/Geometry/`: eight unchanged common sources, the five accepted Mesh repair sources, and the original geometry continuation; independent literal geometry contract alongside them.
- `lemmas/E128Session3kmy/Support/`: the four unchanged original support modules, the direct donor/support wrapper, and independent literal graph, selector and ordered-energy contracts.
- `lemmas/E128Session3kmy/Exceptional/`: the three unchanged original modules `MeshFifteen`, `CoversUnion` and `FifteenAssembly`, required between geometry and the final ordinary-cell assembly. Their exact original sources and seven named theorem targets are bound in `exceptional/source-manifest.json`.
- `geometry/`: immutable generator inputs, source manifests, provenance, exact repair records and original hosted receipts.
- `history/`: the original 2,189-source plan and imports, authenticated common provenance, numerical artifact pins, independent readers and supplementary source audit.
- `harness/`: immutable single-job geometry verification controls. The active request is source-bound; do not edit these controls to waive a failing gate.
- `full-harness/`: separate sixteen-worker numerical continuation and guarded final donor/support assembly, under construction after the geometry gate was activated.

## Runtime and proof gates

The exact compiler is Lean `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, from the hash-verified official release. Formal Conjectures is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`, with all nine package revisions fixed in `harness/pins.json`.

Every new or changed source is compiled with `lean -j1 -DElab.async=false -DwarningAsError=true -o ...`. Every required object is checked in a separate `leanchecker --verbose MODULE` process. This is a fresh independent process per module; it is not described as the checker's distinct recursive `--fresh` mode. Named theorem axiom reports may contain only `propext`, `Classical.choice` and `Quot.sound`. Literal contracts preserve the exact graph, assumptions, selector, mass and ordered-energy statement.

The old eight common sources and objects are deliberately unchanged: their six original nonfatal linter warnings remain visible in authenticated raw logs. Their old compilations are not labelled strict new compilations. They receive current independent kernel checks. Changing these common objects would invalidate the exact basis of the archived numerical objects and require rebuilding the affected descendants.

The original numerical archive partitions into eight common modules, 939 direct numerical roots, 951 historical split modules, 247 deferred modules and 44 final assembly modules. The direct-root raw compiler logs are authenticated. For the 951 historical split modules, source/object bytes and immutable provenance are authenticated; their older raw compiler logs are not reauthenticated by the new reader. All 1,890 numerical objects require current kernel checks. The 247 deferred modules, geometry descendants, 44 final assembly modules and support contracts require fresh compilation.

The complete final closure has 2,248 modules: the original 2,189-source numerical archive, 49 geometry modules, three exceptional-cell modules, one independent geometry contract and six support modules. The final stage requires 103 fresh compilations; with 247 deferred compiles this gives 350 fresh compilations in the complete continuation. The full named-axiom audit has 24 targets. The initial incomplete continuation count of 2,245 was caught by dependency review before activation because `FinalLinks` imports `FifteenAssembly`.

## Durable milestones

| Commit or run | Observed result |
| --- | --- |
| `a991adec6983f51fe0ec5fb83b347695916df93a` | Atomic three-obligation claim; preserved other owners. |
| `91208ecaab9a390f77c248c8a427b3c2c8a8f635` | Original geometry, support, provenance and authenticated common source checkpoint. |
| `d0ec7a5fde86b44e5120eadaf47c13bf7a069629` | Complete initial source plus independently reviewed inert geometry harness. |
| `d0c91349fbd0c9cf74026c3ef5ec57aee2c11c76` | Activated initial immutable geometry request. |
| [Run 49226865882](https://github.com/tharunekam/math-work/actions/runs/49226865882) | Exact runtime prepared; eight common kernels and five Mesh strict compiler/kernel pairs passed. Strict compilation stopped at one unused `mul_ite` simp argument in `IntegerNode`. Full original artifact and all hashes are committed under `geometry/receipts/49226865882/`. |
| `12189ce88b10264a538771ff3d211059b015c1ee` | Numerical provenance reader, split archive pins and expanded literal support contracts. |
| `0c60aed8c2af84d7fc57dd369a97d57c4986980d` | Removed only the observed redundant simp argument; added the required noncomputable annotation to `ArchivedMesh.chart` without changing its type or body; preserved original generation provenance and complete failed receipt. |
| `96e46b41aeaffc7668214f7e2a1b10ce19bd4ca6` | Activated repaired geometry request `3e7a8a2f9c71cda4927ddda81c5fc417dd0112df07046167b97963ba9887aeaf`. |
| [Run 49227921378](https://github.com/tharunekam/math-work/actions/runs/49227921378) | In progress when this checkpoint was written. Read its actual source-bound receipt before assigning a proof status. |

## Continuation

First finish the active geometry replay and preserve any exact diagnostic with a minimal statement-preserving source repair. Then freeze the complete, independently reviewed numerical continuation. Require all sixteen same-run worker receipts, exact one-time coverage, matching source/request/runtime/common-object bindings and strict deferred compilation before joining the original aggregate. The final theorem and literal contracts must discharge every numerical certificate premise.

Do not publish this modular research packet as a complete registered problem. Upstream publication requires an exact registered target, the stock checker on a clean canonical-base branch, its size/axiom gates and a zero-placeholder proof. Keep outstanding claims active only while genuinely working; release unfinished claims to OPEN with exact diagnostics and immutable commits at handoff.
