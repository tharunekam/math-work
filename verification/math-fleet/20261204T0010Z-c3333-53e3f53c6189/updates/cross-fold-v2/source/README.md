# Concrete cross-network auxiliary extension — uncompiled preparation

This packet prepares a deterministic auxiliary assignment for the **same first
66-gate cross counter** as the weighted soundness packet. Its Lean source imports
the existing gate list, all signed gate semantics, and the exact saved CNF block.
It does not copy or simplify those data.

**Status: uncompiled source.** No local Lean command, hosted launch, solver,
network request, official checker, target lease or publication action is part of
this preparation. The repaired weighted source and the generic extension helper
must pass actual checks, followed by this module's own check. Python checks and
independent source reviews are preparation evidence only.

## Exact scope

| Item | Bound or count |
|---|---|
| Network | `cross_exact_three`, the first saved counter |
| Boundary input occurrences | 69, IDs 1082 through 1150 |
| Old-ID bound preserved | Every ID at or below 9150 |
| Gates | 66: 62 full adders and four half adders |
| Gate counts by level | 34, 17, 8, 4, 2, 1 |
| Fresh auxiliary IDs | 9151 through 9282, exactly 132 IDs |
| Saved gate clauses | 896, base rows 60494 through 61389 |
| Saved target units | Seven, base rows 61390 through 61396 |
| Exact combined block | 903 ordered clauses |
| Output IDs, low bit first | 9217, 9251, 9267, 9275, 9279, 9281, 9282 |
| Output weights | 1, 2, 4, 8, 16, 32, 64 |
| Required original input sum | 3 |

The seven unit clauses remain `[9217]`, `[9251]`, `[-9267]`, `[-9275]`,
`[-9279]`, `[-9281]`, `[-9282]`. The source refers to the imported
`crossFormula`, whose literal 903-row binding is a separate theorem in the
weighted module.

## Construction and invariant

`freshGate` checks each gate's signed input IDs against the current allocator
bound and checks that its output literals are exactly the positive next two IDs.
`freshSequence` repeats that check in the imported gate order, advancing the
bound by two. `cross_allocation_certificate` is one closed `decide +kernel`
proof request for the actual 66 gates. It has not yet been executed by Lean.

`extendGate` computes the XOR sum and conjunction or majority carry using the
old assignment and the original signed input literals. `extendGates` executes
these updates recursively. The first update writes 9151 and 9152; the last
writes 9281 and 9282. The input IDs can repeat or have either polarity. Neither
the checker predicate nor the generic proof assumes distinct inputs or an
injective literal substitution.

The inductive theorem proves two facts together: all original IDs at or below
the starting bound keep their values, and every gate in the executed list is
satisfied by the final assignment. A newly computed gate is satisfied by the
generic local extension theorem. Its complete literal support is bounded by
the new allocator bound. The induction hypothesis preserves those values
through every subsequent write. The checked signed half/full characterizations
then transport the entire gate formula's satisfaction to the final assignment.
This proves preservation of every saved gate clause through the exact gate
semantics; it does not replace the formula with an arithmetic premise.

`cross_prefix_invariant` instantiates the same result for **every execution
prefix**, using a proved prefix lemma for the freshness certificate. Thus the
source states and proves the requested earlier-gate invariant at every prefix,
as well as at the complete 66-step execution.

## Composition with weighted soundness

The deterministic function is `crossExtend`. The source proves preservation of
the imported 69-term boundary sum, satisfaction of `assemble crossGates`, and
the following intended concrete result:

```lean
theorem cross_auxiliary_extension (assign : ℕ → Bool)
    (input_three : crossInput0 assign = 3) :
    (∀ idx, idx ≤ 9150 → crossExtend assign idx = assign idx) ∧
      crossFormula.eval (crossExtend assign) = true
```

The gate conservation theorem makes the weighted output value equal the
unchanged input sum. The generic seven-bit decoder then forces precisely the
seven target unit bits. The imported formula equality combines the gate
clauses and units. The hypothesis is the original boundary sum, not a
conservation identity, a supplied auxiliary assignment, or a supplied proof of
gate satisfaction.

This statement is currently **uncompiled source**, conditional on successful
checking of its exact imported modules and this module. It does not establish
physical meanings for the boundary bits, extensions of the other 20 counter
networks, the full strengthened CNF, a kernel refutation, or the complete target.

## Dependencies and evidence

The imports are exactly `CrossExtension35Review` and
`WeightedNetwork35Review`. `PROVENANCE.json` binds their complete source-packet
manifests, their exact repaired source hashes, the accepted signed-gate source,
the actual signed-gate success receipt, the actual weighted V1 failure receipt,
the original ledger, and the saved cross-network data.

The generic extension V2 source is 6,588 bytes, SHA-256
`8ce92f728f0490b3270d5b4fa446db7686e66ec9173254ef90dbadac727a33dc`.
Its separate independent source review is
`CROSS-EXTENSION-PREPARATION-V2-SOURCE-REVIEW.json`, SHA-256
`d508aa57e66bfbe2e31d566a9907f1336d523b3ce1008508c1021868746329cf`.
That review is not a compiler receipt.

Weighted V2 is 84,239 bytes, SHA-256
`cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730`.
Its predecessor's actual run 47276293475 failed at the reserved `variable`
binder and produced 101 recorded parser/cascade error entries. The five signed
dependencies passed 54 reports in that run, but the weighted module did not.
The new draft does not turn that failure into acceptance of the repaired source.

The repaired weighted V2 source subsequently failed in actual run
**47278861761**, commit `59aef16cf812f8cc2c9683643b30ae83f4a2c7fe`.
Its process was killed with exit `-9` after about 214.572 seconds, with no
compiler errors or stdout/stderr, under its 300-second cap. Its cgroup OOM-kill
counter increased from zero to one. The exact raw receipt is SHA-256
`d2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa`;
artifact integrity passed at SHA-256
`512a735f664a3783ac4f84c0be8c7a29a5fb8c11f3ffb955fe578669b836c298`.
The five dependencies still passed 54 reports. No internal declaration boundary
is inferred, and the weighted module remains unaccepted.

The separate independent review of this fold source is
`CROSS-FOLD-PREPARATION-V1-SOURCE-REVIEW.json`, SHA-256
`3baf9bc08dafd639fcb6b7c95a13b98057f9257dd1756d2f5c8b46a1d7a74e81`.
It read all 13 bodies and their exact imported interfaces, found no concrete
source blocker, required no source changes, and explicitly made no kernel
acceptance claim. The reviewed fold source bytes remain unchanged.

The accepted signed V2 source is SHA-256
`476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db`,
bound to actual successful run 47267141299 with five modules and 54 reports.

## Focused reproducible preparation check

Run `python -B verify_static.py` from this folder. The script reads the exact
already present sibling packets and prints JSON. It does not regenerate or edit
sources. Its audit hook rejects file mutations, subprocesses and network calls.

The check verifies all source/dependency hashes and sealed inventories, the
13 theorem/report names, all seven local definition names, both imports, the
actual 66 ordered gate definitions against the original ledger, every fresh
pair and input bound, the support of every saved gate clause, all seven units,
and all scope/status flags. It rechecks source/dependency bytes at the end and,
once present, verifies this packet's final manifest. It does not execute Lean,
claim a universal theorem from sampled assignments, or check a full target.

## Remaining proof gates

The nine generic extension theorem bodies need actual compilation; the repaired
weighted module needs an actual successful 11-report result; and all 13 theorem bodies in
this source need actual compilation and acceptable axiom reports. The concrete
allocator certificate is finite and explicitly present, but its `decide +kernel`
proof has not been checked. Resource and elaboration behavior are unresolved
until those runs occur. Every official/full-target/publication flag remains
false in this preparation.
