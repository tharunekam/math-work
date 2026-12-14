# Row670: full-cursor candidate generation

Session `sess-20261214-0559-941d`. Root's atomic claim: `6e116b03ea19563757c6d2bceb3fbc8731ad5492`.

Status: **PREPARED, NOT GENERATED OR LEAN-ACCEPTED**. The local executor is offline (the no-file Python probe failed with exec-server websocket HTTP502). This packet freezes the source producer, exact input identities and independently written literal contract for hosted execution. It does not claim a new accepted finite row.

## Original case and authorship

Packet670 is ordinary table index84/base5309, exponent53, at original source `61fa3e91347285df3e135ed9ecc204f34b9a0f56:lemmas/E1052H3Ced9/remaining/CellOrdinary5309.lean`.
Its 1,077-byte source is blob`6c5affbfb459e4015395a4ba7577243ba7e7327e`, SHA256`f625b5077105b01bbddb482e5a071f3527f3616a41a42a54160ebb3905d23b89`.
The exact packed certificate is in `case.json` and the unchanged original copy under `inputs/original/`.
Original Witeg/d425/324f/ced9/f2f3 attribution is preserved.
The residual-composition and cached adapter remain byte-identical.
The generation/proof-emission method adapts session7a76's accepted Row607 at
`c503ad715c581280379e25beb50f8b550babb3c8`.

The original whole-cell `decide +kernel` exceeded Lean's 5,000 MiB heap in run 48910875871; this packet does not retry that computation as one proof.
The producer retains the full original pending worklist, depths, state fields, fraction numerator/denominator, ordered tags and instruction code.
It uses 16 actions per segment, with the same original evaluator. This is a smaller proof partition, not a modified statement or a new evaluator.
The known encoded instruction count is 704 and the cutoff is 2^54 = 18014398509481984.
Generation terminates only at the complete cursor([],0), retaining any implicit trailing zero instructions.

## Generation ABI

Stage the first three `input-bindings.json` entries at their exact `destination` paths under a fresh project.
Compile them in the listed order with pinned Lean 4.33.1; set LEAN_PATH to that project plus the ordinary pinned defaults.
Copy `generation/GenerateRow670.lean` into the project's generation directory.
From the project directory run the pinned compiler:

```text
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true --run generation/GenerateRow670.lean
```

The only generated data file is `project/row670-cursors.json`.
It contains arbitrary-precision JSON integer numerals. Preserve its original text; do not round-trip it through JavaScript Number.
Then run the frozen emitter:

```text
python3 generation/generate_modules.py --cursors PROJECT/row670-cursors.json --output EMPTY_GENERATED_DIR
```

The emitter creates:

- `lemmas/E1052Session941d/Row670/Cursors.lean`;
- `Segment00.lean` through `SegmentNN.lean` in the same directory;
- `Final.lean` in the same directory;
- `row670-generated-manifest.json`, binding every emitted source;
- `row670-generated-texts.json`, retaining all exact UTF-8 source contents and the original cursor JSON text for connector-safe extraction.

There must be at least 44 segments; the final number is recorded from actual generation, never assumed.
The original `Literal.lean` contract is a separate frozen Git source and must be added to the generated source closure.
Every generated result is explicitly marked GENERATED_UNVERIFIED.

## Required subsequent gate

Freeze and independently review the actual generated files before using the unchanged accepted Row607 verifier.
Require strict source compilation, a new object family for every module, exact independent literal types, all named standard-only axiom reports, and separate native kernel replay.
The type targets are the unchanged original position, packed-test Boolean equality, and semantic search closure.
Generation and static source review are not proof acceptance.
Original failing artifacts remain failures.
The full H3 assembly belongs to b3e8; this packet owns no other finite row, final assembly or publishing scope.
