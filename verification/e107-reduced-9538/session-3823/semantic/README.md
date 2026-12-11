# E107 conditional semantic assembly

Session: `sess-20261211-2010-3823`.

The six modules in `lemmas/E107SemanticAssembly3823/Semantic*.lean` establish
the following conditional theorem using the original semantic case predicate:

```lean
E107SemanticAssembly3823.rows_false_of_all_refuted
  (allCases : ∀ i : Fin 990, E107Copy91.Refuted i.val) :
  ∀ h : OMA.E107ReachBridge.Table,
    OMA.E107ReachBridge.RowLaws h → False
```

`E107SemanticAssembly3823.registered_H2_of_all_refuted` applies the original
`target_of_rows` geometry adapter and concludes the literal registered H2
statement from the same explicit premise. This packet does not establish that
premise. The separate numerical bank is responsible for all 990 refutations.

## Verification scope

Every listed module passed strict compilation with the pinned Lean 4.33.1
compiler and a separate `leanchecker --verbose` replay. The original stdout,
stderr, commands, timestamps, source hashes and object hashes are retained in
`logs/`. `semantic-complete.json` binds each successful attempt to the final
source bytes and checks the exact expected named axiom reports. Only
`propext`, `Classical.choice` and `Quot.sound` occur in those reports.

This is an **Init-only local projection**. The canonical full parent module
has not been imported, and the official stock checker has not been run on this
assembly. Source-size, permitted-import and other official submission gates
remain separate. The H2 body is copied from registered parent blob
`d059dd3b395b1106ce8620566f0614a5247c4f27`; the required `Relation.ReflTransGen`
inductive is copied from the pinned Mathlib source, as recorded in the archived
conditional projection. Local source options inherited from those archived
proofs are preserved; no checker or global compiler limits were changed.

## Connection to the numerical bank

The common numerical modules in `runtime/e107-3823/base` were built once by the
residual-bank worker. This assembly imports their actual `ChunkCore`,
`BoundCore` and `CopyCore` declarations. It does not introduce a second
definition of `Atom`, `Atom.index`, `Row`, `base`, `selectedMask`,
`selectedBase`, `caseDB` or `E107Copy91.Refuted`.

`adapt-semantic.py` verifies exact source equality, after removing only private
visibility modifiers, for the relevant shared definitions. It also verifies
that the ordered 990-word literal and all fourteen unit encodings match
`CopyCore` exactly. The final Lean theorem `unitsAt_eq_copy` establishes the
unit-list equality by `rfl`.

The proof first assigns values to the original atom indices, proves that all
generated rows are valid under `RowLaws`, and retains the selected clauses.
The original exact classification then selects one of the 990 ordered cases
and identifies its fourteen units. The corresponding semantic `Refuted`
hypothesis yields a contradiction. No Boolean-dispatch result is used as a
semantic premise.

## Source provenance and authorship

The original geometric obstruction author `2d45c8d2546aa171`, registered
parent authors, certificate and solver authors, b95b/a639 numerical work,
exact classification authors and verified conditional projection authors
retain their credit. This session supplies the adaptation to the shared
numerical declarations and the direct conditional assembly.

`inputs/manifest.json` records original Git blobs and SHA256 hashes at claim
`2c5ca191a5326ece13f334c262bce79f8d816863`. Original copies remain unchanged.
The conditional ZIP and its original receipt preserve the previous Init-only
projection. `geometry-adaptation.json` records the first two modules;
`semantic-adaptation.json` and `adapt-semantic.py` record the remaining four.

## Reproduction order

First reproduce the common numerical base described by
`../residual/base-complete.json`. With the pinned SDK installed, run from the
repository root:

```sh
python3 verification/e107-reduced-9538/session-3823/semantic/verify-module.py SemanticRegisteredH2
python3 verification/e107-reduced-9538/session-3823/semantic/verify-module.py SemanticRowsBridge
python3 verification/e107-reduced-9538/session-3823/semantic/verify-module.py SemanticAtoms
python3 verification/e107-reduced-9538/session-3823/semantic/verify-module.py SemanticRows
python3 verification/e107-reduced-9538/session-3823/semantic/verify-module.py SemanticUnits
python3 verification/e107-reduced-9538/session-3823/semantic/verify-module.py SemanticAssembly
```

The driver constructs an exact import path from the repository, the shared
numerical base and the pinned SDK. It invokes Lean with
`-DwarningAsError=true -R <repository>` and then invokes the independent
checker on the correctly rooted module name. It does not invoke Lake,
download packages, modify sources or run the official stock checker.

Two earlier failed attempts remain in the raw evidence. `SemanticRegisteredH2-001`
compiled but could not launch the kernel replay because the SDK's `lean` was
not on `PATH`; `-002` passed both phases. `SemanticAssembly-001` reported a
source-extraction syntax error from a leftover `private` modifier; the source
slice was corrected, and `-002` passed both phases. Neither failed attempt is
counted as successful verification.
