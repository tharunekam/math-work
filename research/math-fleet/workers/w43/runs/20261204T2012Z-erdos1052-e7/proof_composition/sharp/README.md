# Compact Sharp certificate pilot

The data-only phase is **PASS**: the decoder and all three packed chunks
compiled with Lean 4.33.1, `-j1 -M2048 -DwarningAsError=true`.
All six stream-consumption/checker theorems depend only on `propext` and
`Quot.sound`; there is no `sorry`, custom axiom, or native evaluation.
The four modules took 20.925243 seconds total, with maximum process RSS
1,005,836 KiB. Source-bound details are in `data.pilot.receipt.json`.

The exact mathematical source split has been applied, preserving every
soundness theorem body. Recompiling those two modules and checking the
separate opaque-child application are pending their coordinated heavy
window. No complete exponent-seven certificate or catalog theorem is claimed.

## Source and scope

The immutable input is `generator/sharp-packing-pilot-2097152.json`, SHA-256
`8c77e35f17850880488eae73b2ca3da81ec590555d31a4f7ab29aeb06baf0e78`.
It uses seed modulus 2,097,152, global three-adic budget 7, Fermat bases 2, 3,
and 5, and window multiplier 4. The earlier 1024 fixture is not used.

The source state is
`X = [7933, 5503, 5167, 3967, 43, 31, 19, 17, 13, 11, 7, 5, 23, 137, 547]`,
`N = 7934`. Its root cutoff is `U = 41959`, with `V = 167836`.
The complete local tree has height six. These are conditional subtree
computations under the `SevenHigh.Ctx` and `SevenHigh.St` predicates, not an
initial state covering every number in the target problem.

The varint reader and recursive buffer-threading design are adapted, with
attribution, from @nocluetoday's `FiveHigh.readVar` and `decodeCert` in
[PR #52334](https://github.com/lefttosolve2/open-math-agents/pull/52334), source
head `437342f54bc5f1b4e2771b7175215298c7bbe742`. The inspected full source SHA-256
is `5b1ce04ed9619bc12388b178d9250fa0cf32e834d97178dde8f86a14cf137270`.

## Representation

`SharpPacking.lean` decodes an ordinary `SevenHigh.SharpCert`. It changes
neither `sharpCheck` nor `sharpSound`. Branch primes are computed using the
existing `rangeCandidates` and `fastSkip`, then sorted and deduplicated by
a transparent structural insertion routine.
Consequently, the stream does not store child prime values or child counts.

Bits are consumed from the least significant end of the natural-number
buffer. The tags below are written in consumption order:

| Tag | Decoded value |
| --- | --- |
| `0` | Terminal `.node N (windowMultiplier * N) []`. |
| `10` | `.cut`, which the checker accepts only at a listed hole. |
| `11` | A base-128 varint giving `U - N`, followed by one recursive encoding for each implicit branch. |

The window multiplier is an explicit parameter, so changing a numeric tail
bound does not require changing this format. The first pilot stores exact
cutoff differences; it does not quantize them. The varint reader has a
24-byte fuel bound, so the encoder rejects fields wider than 168 bits.
The certificate decoder and checker use fuel 64 for this height-six example.
An appended one-bit sentinel permits an exact stream-consumption check.

The untrusted Python generator validates the explicit branch lists against
the frozen search model, checks source hashes, reconstructs all encoded
trees independently, and verifies the sentinel. Lean must then prove both
stream consumption and `sharpCheck = true` for each chunk. The decoder is
not trusted to preserve the intended certificate: the original checker
still validates whatever ordinary certificate it produces.

## Opaque child composition

The first branching node has incoming prime 10333. Its two children become
separate closed chunks, and the parent chunk replaces them by two cut holes.

| Chunk | Nodes including cuts | Height | Payload bits before sentinel |
| --- | ---: | ---: | ---: |
| Child at 63463 | 8 | 4 | 223 |
| Child at 131071 | 5 | 4 | 97 |
| Parent with two holes | 4 | 3 | 56 |

The combined payload is 376 bits, or 47 bytes before the three sentinels.
The fixture's previous explicit-prime varint estimate was 103 bytes for the
unsplit fifteen-node tree. These measurements describe this example only.

Each child check has an empty hole list. `sharpSound` converts it to a
conditional exclusion theorem. The parent uses those theorem constants
to discharge its two hole obligations. Parent proof checking therefore
does not evaluate the complete descendant certificates again.

## Verification procedure

Generate the bounded example with the pinned, immutable version-one model:

```bash
python generate_pilot.py ../../generator/sharp-packing-pilot-2097152.json pilot_generated
```

The executable driver file, model file, and arithmetic snapshot must match
the input hashes. The immutable driver is `durable_sharp_v1.py`; the evolving
experimental driver is not imported.

Computational and mathematical verification are separate:

```bash
source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh
python check_split_pilot.py data
python split_data.py --apply
python check_split_pilot.py proofs
python check_split_pilot.py sound
```

The first phase imports only `SevenHighData`, `SevenArith`, and `FermatCore`.
It checks the six expected axiom reports, treats warnings as errors, records
individual-process memory, and stops at a failure. The two later phases
recompile unchanged mathematical theorem bodies and apply `sharpSound` once
in `SharpPackedSound.lean`. The parent application cites the two child
exclusion theorem constants. Each generated source is checked against the
512 KiB file-size limit.

`split_data.py` preserves the original verified sources and receipts in
`baseline_sources`, stages exact extracted files in `prepared_split`, and
records hashes for every moved declaration. It moves 26 declarations from
`SevenHigh` and 24 from `SevenFixed`. The computational declarations retain
their namespaces and bodies, while mathematical theorem bodies remain in
their companion modules. Existing baseline object files are preserved in a
separate build directory. The script refuses any intervening source edits.

## Diagnosed kernel-reduction failure

The original aggregate baseline failed, and its complete source and receipt
are preserved in `failed_baseline_20261204T211855Z`. The obstruction was the
imported library `List.mergeSort`, which does not kernel-reduce on the isolated
two-element list `[131071, 63463]` in this toolchain. The exact small reproducer
and failed receipt are `diagnosis/SortTiny.lean` and its matching receipt.
The original divisor arithmetic, imported Fermat witnesses, and first
one-element branch all passed independently. Replacing the decoder-only
sort/deduplication with `insertPrime` fixed the real pilot. The original
`sharpCheck` and all mathematical soundness definitions were unchanged.

The failed aggregate also reported two assembly style warnings (repeated
module documentation and two consecutive introductions); the current
separate-module layout and combined introduction resolve them. Failed
checks are diagnostic evidence and never counted as proofs.

The staged data modules independently compiled under the same 2 GiB cap.
Their exact receipts reside in `diagnosis/SevenHighData.receipt.json` and
`diagnosis/SevenFixedData.receipt.json`. Final proof/sound receipts will be
recorded separately; the old failed aggregate receipt is retained until a
combined passing receipt is produced.
