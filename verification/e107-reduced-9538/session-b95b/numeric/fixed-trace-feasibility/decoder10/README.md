# Case 10 compact packet gate

Both numerical theorems passed Lean 4.33.1 with warnings treated as errors and independent `leanchecker` replay. The axiom audit for each theorem reported only `propext`. The evidence covers one packet and its numerical replay. It does not establish the registered theorem or feasibility for the other 989 cases.

- `Base91Chunk10.lean` imports only Init. Its two local structures mirror Fleet107. The equality compares all eight decoded steps, including 479 parent references and the zero weakening clauses, against the exact explicit trace in [FixedCase10.lean](../../fixed-case10/FixedCase10.lean).
- `Base91ChunkReplay10.lean` uses the actual numerical Fleet107 types. It verifies the decoded packet directly with `traceChecks` on the packed 9,538 rows and 14 case units. The proof uses no equality or correctness assumption about the decoder.
- `packet10.mjs` independently regenerates the packet from [certificate.json](../../fixed-case10/certificate.json) and checks both Lean source files. Run `node packet10.mjs > /tmp/packet10.txt` in this directory. The exact ASCII payload has 1,046 bytes and no trailing newline.

## Packet format and limits

Each printable pair gives a 13-bit little-endian group. Digits use byte values 35 through 126 excluding backslash. The event count occupies 11 bits, the parent count for each step occupies 9 bits, and each parent ID occupies 14 bits. The first ID is `Step.first` and all remaining IDs form `Step.rest`. The decoder always supplies `⟨0,0⟩` for weakening. It produces an untrusted list, so the resolution checker still has to verify that list. Truncated input is zero-padded and the decoder makes no claim about malformed encodings.

A single 1,046-byte string exhausted the kernel memory limit at `-M1800`. The successful source uses 33 strings of up to 32 bytes each. Relative to a single quoted string, a list of `c` quoted strings adds `3*c - 1` bytes. Applying that overhead to the earlier measured payload lengths gives 258,281 bytes for the largest of 32 optimally balanced contiguous ranges including match branches. With the previous estimate of 283,745 shared bytes this exceeds the 524,288-byte cap by 17,738 bytes even before the decoder. The range calculation is a size estimate only.

## Reproduce with the pinned runtime

For the standalone equality, run the following from this directory with the pinned Lean binaries on PATH.

```sh
lean --root=. -j1 -M1800 -DwarningAsError=true -o Base91Chunk10.olean Base91Chunk10.lean
LEAN_PATH=. leanchecker -v Base91Chunk10
```

For direct replay, use the numerical projection described in the [fixed certificate instructions](../../fixed-case10/README.md) from event commit `faac925786c21ad2c677c98ba980833204c4a055`. Compile NumericCore and NumericRows first. Their source and object hashes in [receipt.json](receipt.json) match the explicit fixed case. Copy `Base91ChunkReplay10.lean` into that projection directory and run the following there.

```sh
LEAN_PATH=. lean --root=. -j1 -M1800 -DwarningAsError=true -o Base91ChunkReplay10.olean Base91ChunkReplay10.lean
LEAN_PATH=. leanchecker -v Base91ChunkReplay10
```
