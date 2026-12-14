# Exact original H3 row607 certificate

Session: `sess-20261214-0603-7a76`.
Ownership claim: `1bda5234972f1604c9fc99f1f3bde27ce1e5e911`.
Scope: original manifest row607, `SixHoles22621`, position66 only.

## Result and current verification boundary

The complete candidate compiles on Lean4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, using one thread, a3500MiB
Lean memory cap, and warnings as errors. All24 proof modules (three frozen
dependencies plus21 new modules) produced clean output and exit0. Detailed
development receipts are in `development-receipts.json`; the sequential
segment log is `development-batch.stdout`.

These development receipts precede the independent clean snapshot build,
literal external type/axiom contract, and fresh native LeanChecker replay.
The canonical harness owns that final gate; this document does not claim
those later checks have completed. Sources are frozen after successful
development compilation.

## Exact statement retained

Final module: `lemmas.E1052Session7a76.Row607.Final`.
Public namespace: `E1052Session7a76.Row607`.

* `position` is the original conjunction for `sixHoleRows[66]?` and
  `sixHolesCells[66]?`, with the original literal packed certificate.
* `accepted` proves the unchanged `WitegNumericInstructions.test .sixHoles
  22621 <original packed certificate> = true`.
* `closed` concludes `(searchMode 22621 53 .sixHoles).unresolved = 0` by
  applying the original `single` theorem to `accepted`.

The immutable original source is preserved unchanged at
`original/CellSixHoles22621.lean`. Its repository location is
`tharunekam/math-work@61fa3e91347285df3e135ed9ecc204f34b9a0f56`, path
`lemmas/E1052H3Ced9/remaining/CellSixHoles22621.lean`, Git blob
`3c7cda5999df64d7d2583d6463b665ef8a0a66b7`, SHA256
`52f152065646a4579d336f745b92b0f7b53c623f967ffddf6f69bf7472fa3f28`.

## Proof architecture

The packed certificate decodes to591 actions (176 branch,385 prune,30
lower). The cutoff exponent remains55. The original initial frontier is
exactly `[(55, some ⟨2048,[31,223,607],Fraction.one⟩)]`.

`GenerateRow607.lean` computes20 proposed literal cursors using the frozen
cached evaluator. This native execution produces untrusted data only.
`generate_modules.py` emits19 independent segment obligations and the
composition proof. Each obligation uses `decide +kernel` to check equality
of the complete resulting cursor: every pending depth, optional state,
lower bound, ordered tag list, exact rational numerator/denominator, and
remaining code. The proposed initial literal cursor is independently
checked against the original packed-code expansion. The final cursor is
exactly `([],0)`.

Every segment has a fuel allowance of32. The first18 consume576 actions;
the final segment consumes15 and stops at the empty frontier, leaving17
unused fuel. The proof does not pretend that the certificate has608
actions. Maximum pending frontier size is19 states.

The frozen `checkSegment_preserves_residual` theorem converts each checked
transition to an equality of exact original residual decoder results.
Nineteen equalities are composed. The frozen `test_of_residual` theorem
then reconstructs the original Boolean acceptance statement. There is no
native proof axiom, custom axiom, placeholder, weakened state projection,
or substituted certificate.

## Frozen dependencies and compilation order

1. `PureNumericDefault.lean`: original same61fa3e commit, path
   `lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean`; Git blob
   `900aa63f3c5c4f730f6bd0cf57e7bcab624fd965`, SHA256
   `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`.
2. `lemmas/H3ResidualF2f3/Composition.lean`: Git blob
   `99f5e92b51879b5abea45d88790fe29eb2442891`, SHA256
   `ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b`.
3. `lemmas/H3SegmentedF2f3/Adapter.lean`: Git blob
   `e39ffdc48eb1df5529125e4c224eaedcd7fee6df`, SHA256
   `3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f`.
4. `lemmas/E1052Session7a76/Row607/Cursors.lean`.
5. `lemmas/E1052Session7a76/Row607/Segment00.lean` through `Segment18.lean`.
6. `lemmas/E1052Session7a76/Row607/Final.lean`.
7. Independent `review/Row607Contract.lean` (separate reviewer/harness gate).

The21 new proof modules total64,759 bytes. Full literal cursors occupy
44,569 bytes. The frozen base plus both generic helpers plus all new proof
modules total429,852 bytes before removing repeated imports or comments,
below the524,288-byte single-file budget by94,436 bytes. This does not
assert that a flattened file has itself been compiled.

## Reproduction and integration

The development command template from this directory is:

```sh
env LEAN_PATH=. /workspace/scratch/0a03c6b9bb35/lean-minimal/bin/lean \
  -j1 -M3500 -DwarningAsError=true -o <module>.olean <module>.lean
```

After the three dependencies compile, `lean --run GenerateRow607.lean`
writes `row607-cursors.json`; `python generate_modules.py` deterministically
emits the candidate files and `row607-generated-manifest.json`. That
manifest binds all21 source hashes. Generated native data alone has no
proof status.

The whole original H3 problem remains the responsibility of its assembly
owner. This row proof can be imported and its `closed` theorem selected for
manifest row607, or its exact `accepted` theorem can replace the original
direct monolithic computation. No other row is claimed or marked proved
by this work. Git branch publication and ownership release remain with the
parent session.
