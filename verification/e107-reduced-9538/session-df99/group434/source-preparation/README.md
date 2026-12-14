# Group434 exact source preparation

Session: `sess-20261214-0410-df99`.

The eight owned Lean files were prepared only after parent confirmation of
atomic claim `ba5aeef56e13f7b87884bb4da4d8c8e8810214a9` and its pushed native
readback. The bound claim JSON SHA-256 is
`f21f52f3b4b50de29b85ac6f7b8792fa7494ea813c8954254741aecc226f85bc`.

Status: **SOURCE_PREPARED_EXACT_INVERSES_PASS_LEAN_NOT_EXECUTED**.

## Exact changes

- `Intermediate.lean` copies original reduction07 `[434,512)` from immutable
  `b6e1c930043bbd5dbd883a7db46735e5ce6b2135` and changes only its first credit
  comment marker from `/-` to `/-!`.
- `Leaf16.lean`, `Leaf17.lean`, and `Leaf18.lean` copy the exact original
  certificate proofs for `[434,475)`, `[475,502)`, and `[502,512)` with the
  same single-byte module-comment repair.
- Each corresponding `Validation/Leaf*.lean` adds exactly 64 namespace bytes
  around the repaired source. Namespaces are `E107Group434Leaf16_Df99`,
  `E107Group434Leaf17_Df99`, and `E107Group434Leaf18_Df99`.
- `Validation/CloseGroup.lean` is a 1,195-byte direct composition. It imports
  `E107Group434ValidationLeaf16_Df99` through `18_Df99` and defines
  `E107Group434Df99.closed` at the original quadrant H4 by applying unchanged
  reduction07 to the three leaf solutions. It adds no premise and sets both
  implicit-variable options false.

Every inverse comparison succeeds exactly. Original imports, theorem types,
proof bodies, certificate data, and author credits are unchanged in the four
stock copies. Validation inverses recover those copies exactly. The source
inventory contains no `sorry`, `admit`, custom axiom declarations, `unsafe`,
or `native_decide` code tokens. The largest file is 481,732 bytes, below the
unchanged 524,288-byte source cap.

The accepted historical Case373 quadrant and peer-owned compacted Root were
read and hash-verified only. They were not edited. No Git operation, ownership
ledger mutation, remote write, gate change, or workflow activation occurred.

## Evidence and reproduction

`source-manifest.json` binds all eight output paths, hashes, Git blob IDs,
module aliases, exact targets, original source references, transformations,
and read-only prerequisite identities. `prepare.stdout.json` and
`prepare.stderr` retain the preparation output; stderr is empty.

From the workspace root, reproduce with:

```sh
python3 audit/group434-sources-df99/prepare_sources.py --repo e107
```

The script writes only the exact eight claimed source paths. It permits
byte-identical existing files and refuses to overwrite different contents.
Its manifest deliberately records Lean compilation, kernel replay, official
stock acceptance, Group434 completion, and registered-root completion false.
Independent source review and the actual pinned canonical gate remain next.
