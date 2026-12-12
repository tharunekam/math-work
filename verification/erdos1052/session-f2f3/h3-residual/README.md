# Exact residual composition

Session: `sess-20261211-2242-f2f3`.
Claim: `h3_exact_residual_composition_f2f3`, accepted at
`44f475c8cdea705abec952221be4b1b1d87a4ad2`.

## Result and scope

`lemmas/H3ResidualF2f3/Composition.lean` proves an exact continuation interface
for the unchanged `WitegPricesRun.decode`. A finite `advance` preserves the
original decoder's residual computation. Independently checked segments can
therefore be composed by equality transitivity. Completing the residual with
`some 0`, together with the original configuration checks, proves the exact
original `WitegNumericInstructions.test mode w cell = true` statement.

Zero segment fuel returns the complete cursor. It does not assert acceptance.
Every child, its original remaining depth, and all unconsumed certificate code
remain represented. A `none` child or a nonempty item at zero decoder depth
still rejects. Reaching an empty worklist preserves the remaining code, which
must be zero before the original Boolean test can be concluded.

This packet proves the generic interface only. It evaluates no literal row,
does not close H3, and does not assert a stock-checker submission verdict.
Original search/action mathematics, numeric verifier/certificates, and ced9's
worklist organization retain the credits in the source header.

## Frozen verified bytes

| File | SHA256 |
| --- | --- |
| `lemmas/H3ResidualF2f3/Composition.lean` | `ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b` |
| `Signatures.lean` | `81da5dd99467baf13e3b3eddfcf5965c5fa194f75161f3b095a85ff38fd94b96` |
| `Axioms.lean` | `0f6bf6a13a77ab3295330b7d6d7e517c019e361cc18adebf820081c6883eee40` |
| `verify.py` | `c86091578950473c3d37baa48bc5978891a23d84297b5ad37e165fd984b68f70` |
| `receipt.json` | `bc28aba4032a830ab1e5e266e3241904d27d3929c915f495b520b5ddf94f83e8` |

The successful receipt records all seven commands, their exact arguments,
working directories, exit codes, raw stream paths and hashes, compiler
identity, source hashes, and generated object hashes. Strict compilation of
the source and explicit signature file exited zero with empty stdout/stderr.
Native kernel replay separately checked the inherited base, this module, and
the signature module. All 15 named declaration reports were present; their
axioms were contained in `propext`, `Classical.choice`, and `Quot.sound`.

## Dependency provenance

The sole imported problem module is `PureNumericDefault`, using the exact
original bytes from source commit
`61fa3e91347285df3e135ed9ecc204f34b9a0f56`, path
`lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean`.

| Material | SHA256 |
| --- | --- |
| Original source, 350975 bytes | `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c` |
| Original object, 9561520 bytes | `17d6165e17493bfb30a5eff642ed152c886213d6f3b9c8b9f805c6779833f9b9` |
| Original shard-0 block-0 archive | `f684102ef81c888dd8b9c39b1f0811f9851806b76d83104765d072dfccdc7104` |
| Dependency preparation receipt | `6961e5419d60ea068c1ad0077a109ef949c8282b4636a173aba66f84a8258120` |

The archive is preserved at
`verification/erdos1052/session-f2f3/h3-grid/run-48903108619/bundles/s0/block-0.tar.gz`.
Its selected members were checked against the archive index and the source
was additionally compared to the original Git blob. The original compile and
kernel logs, module receipt, and toolchain receipt are retained under
`inherited-evidence/`. The preparation receipt's
`borrowed_base_replayed_locally: false` describes the time of extraction;
the subsequent final receipt records the successful fresh local kernel replay.

## Reproduction

Use an isolated copy of the verified checkout so that a new run does not
overwrite this frozen receipt and its logs. Install the exact Lean release:

```text
Lean 4.33.1
commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
Linux x86_64 release archive SHA256
890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
```

The inherited `toolchain.json` gives the exact executable hashes. The driver
checks those hashes before any proof command. Set `H3_RESIDUAL_LEAN_BIN` to
the directory containing that release's `lean` and `leanchecker` executables.

The object under `deps/` is intentionally ignored by Git. Restore only the two
named `native/PureNumericDefault.lean` and
`native/PureNumericDefault.olean` members from the authenticated original
archive, checking the archive hash and the two member hashes above before
writing them as `deps/PureNumericDefault.lean` and
`deps/PureNumericDefault.olean`. Do not infer trust from a matching filename or
reuse a differently built object. The retained inherited evidence belongs to
that exact object.

From the isolated repository root, run:

```sh
H3_RESIDUAL_LEAN_BIN=/absolute/path/to/lean-4.33.1-linux/bin \
  python3 verification/erdos1052/session-f2f3/h3-residual/verify.py
```

The driver sets `LEAN_NUM_THREADS=1` and orders `LEAN_PATH` as
`h3-residual/deps:h3-residual:repository-root`. The specific roots must precede
the repository root so that native replay resolves the standalone
`Signatures` module with the same name used by its compiler. The owned source
and contract commands use `-j1 -DElab.async=false -DwarningAsError=true
-DautoImplicit=false -DrelaxedAutoImplicit=false`. The driver also freshly
replays the original base before compiling the owned module.

## Preserved development repairs

The first source elaboration exposed two small proof-expression issues:
`decode_succ` needed a final reflexivity step after simplifying the original
forcing wrappers, and `decode_of_advance` needed an explicit
`rw [residual_singleton] at same` rather than a simplification sequence that
unfolded the singleton too early. These repairs changed neither theorem
statements nor the original decoder.

The first complete gate attempt then passed source and signature compilation
but could not resolve `Signatures` during its native replay because the broad
repository root preceded the narrower signature root in `LEAN_PATH`. Its
failed receipt and raw logs remain in `attempt-01/`. Reordering the search
roots fixed that infrastructure issue. The final coherent gate reran all
commands and passed; no failed evidence was relabeled as a successful proof.

## Boundary for subsequent work

A literal segmented pilot needs its own claim, source manifest, resource
policy, and kernel receipts. Preserve this frozen module. A separate adapter
may use the original `forceConfig`, `forcePacket`, and
`WitegPriceCache.withTable` wrappers and prove equality to `advance` using
their existing equality lemmas. This keeps the original cache behavior while
the already checked residual theorem supplies the exact final test bridge.
Any native endpoint generation is untrusted input: every segment equality
and the final original test statement still require kernel checking.
