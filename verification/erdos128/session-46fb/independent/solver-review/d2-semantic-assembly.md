# D2 semantic assembly helper and generator plan

Session: sess-20261214-0605-46fb. Scope: the existing owned D2 donor claim.

## Delivered candidate

`E128Session46fb.D2Assemble` imports only the borrowed Compact14 Tree module and contains two ordinary theorems:

- `system_ext`: two linear systems are equal after pointwise proofs for every row coefficient and beta.
- `split_sound`: complete semantic cores for `s.append a b` and `s.append (-a) (-b)` imply the core for `s`, for every integer row, integer beta, and Compact graph.

Both child premises universally quantify over arbitrary nonnegative weights and retain their full appended-system hypotheses. The parent result retains the original system alone. The proof uses the real linear order on `lin (affine40 a b) w`; the nonpositive case uses the exact signed-normal identity already proved in Compact14. No mass normalization or positivity of total mass is required.

The independent contract expands both appended row arrays, their integer casts and finite sums, the dominated nonnegative witness, homogeneous half mass, and ordered energy bound `mass(w)^2 / 25`. It makes no reference to `Good`, `Holds`, `lin`, `affine40` or `append` in the endpoint type. Its dependent conditional is function-valued before coordinate application, exactly as in the structure definition.

The source is adapted from the accepted session82f0 FullExplicit.Support and Assemble proofs; Compact14 is credited to session1a4f, and the original framework to W9061604/W160/W17/@AmfixXx/@sanchan. The restored local harness source gate, literal-contract source gate and contract-schema builder accepted these candidate bytes. The four owned targets and five fixed generic targets were confirmed. These checks do not compile Lean, and the new source and contract have not yet been compiled in Lean. No leaf or complete D2 semantic core is supplied.

## Candidate paths and content

| Path | Git blob | SHA256 |
|---|---|---|
| lemmas/E128Session46fb/D2Assemble.lean | 95032eb812d976f0b53c510834ffa149678a9a2d | a39754736a99f558a17494bb6cc68f1dfd0dce11037367b80dc1ad9247e026fb |
| verification/erdos128/session-46fb/harness/contracts/d2-assemble.lean | 8a91414b14aad07081f422ce107220f656a8a94a | 6f8786821677409363e3fa34fd1ee12adba082bca497fe9f05303e2b5be452d0 |
| verification/erdos128/session-46fb/harness/specs/d2-assemble.json | abf734f8bbe0fbaf70630a5b180155fe49b31e26 | aa9e2bfc46f7d2adc50fd97d8bc161fddd37b9b290eb4e38e9a0ec05240f68bd |

The contract replaces an earlier uncompiled blob ddda2e696f4ff5d118fa6826a92f7b7ed4c5c22d. The replacement only positions coordinate application outside the dependent row conditional, avoiding an unnecessary conversion lemma. The owned source and spec did not change.

The standalone spec selects the existing `compact14_1a4f_054d3f13` profile and audits the two source theorems and two literal contract theorems, in addition to the profile's five fixed generic targets. Root may merge this one-module support dependency into the separate leaf-probe gate. It does not depend on D2Domain or require any concrete graph.

## Generator architecture

1. **Freeze the exact inputs and coverage.** Consume the independently checked rational q-packet or a fully covered exact union of cached subtrees. Bind the graph, domain, base rows, source hashes, packet bytes and every ordered signed path. An open cache is not a full proof. If consuming an adaptive conditional packet, retain its full seed prefix and attach it only to the identical frontier of its parent tree.

2. **Encode each split once.** For a packet split with integer normal `a` and rational threshold `b`, set `q = denominator(40*b)`, `A = q*a`, and `B = 40*q*b`. Check `q > 0` and that `B` is integral using exact Fraction arithmetic. The positive child appends `A,B`; the other child appends their exact negatives. Use the same encoded row objects in leaf data, append-chain definitions, path manifests and branch assembly. Never independently round or renormalize the two sides.

3. **Reuse the reviewed rational leaf encoding.** The current D2 emitter already scales row-dual coefficients and facet-product multipliers by these row scales and checks all196 integer residual entries against the rational identity. Preserve those checks. The Lean leaf should use `D2Domain.graph` directly so that graph identity is shared by construction, rather than introducing another structurally identical graph and later needing a transport proof. In the shared data contract, separately prove the finite equality of the emitter's literal14-by14 adjacency table with `D2Domain.graph.adj` (equivalently, with the original `if donorRel true i j then1 else0` table) using ordinary `decide +kernel`. This binds the emitter's edge order and arithmetic table to the original graph once, without defining a second graph in every leaf.

4. **Bind every leaf to its actual append chain.** Define a leaf's `system` by starting at `D2Domain.baseSystem` and appending every scaled signed path row in order. Also emit a literal row/beta table for arithmetic checking. Prove every row coefficient and beta equals the append chain using ordinary finite `decide +kernel`, then apply `D2Assemble.system_ext`. A literal checked system alone is not an assembled leaf until this equality is established.

5. **Export a semantic leaf theorem.** Prove the literal `CheckLeaf`, transport it to `system`, and obtain `sound : ∀ w, nonnegative w → system.Holds w → Good D2Domain.graph w` by the existing `leaf_sound`. This is the interface consumed by branch assembly. Leave all base and path hypotheses present at this stage.

6. **Fold the exact tree into named cores.** For each internal node, apply `D2Assemble.split_sound parentSystem A B graph childGe childLe`. The two child theorem types enforce the exact signed append systems. Group bounded subtrees into ordinary modules, using the accepted D1 default of at most64 leaves as a starting size. Each group exports one semantic core. Avoid building or kernel-evaluating one giant `CheckTree` term.

7. **Verify deterministic shards and assemble.** Freeze a cost-based partition of leaf modules and the exact dependency/source manifest. Adapt D1's structural scheduling factors from13/21/169 to14/23/196, without treating the proxy as a measured runtime prediction. Each shard strictly compiles and kernel-checks its leaf and literal-contract modules, then performs named axiom audits. Import only authenticated source objects into final assembly; exclude shard-specific guard/audit objects, require all shards to pass, require shared dependency bytes to agree, and rehash imported objects after final assembly.

8. **Discharge the donor endpoint.** Once every branch of the complete oriented root is covered, the root theorem has precisely `∀ w, nonnegative w → D2Domain.baseSystem.Holds w → Good D2Domain.graph w`. Apply `D2Domain.sparse_of_core`; its already separate reflection theorem removes orientation. Then run the literal original donor endpoint contract and any original support-row transfer. No split, seed, orientation or external core assumption may survive the final donor theorem.

This plan reuses the accepted D1 assembly architecture and the existing exact D2 leaf arithmetic. It supplies neither the currently open full D2 packet nor a claim of kernel acceptance for these new helper candidates.
