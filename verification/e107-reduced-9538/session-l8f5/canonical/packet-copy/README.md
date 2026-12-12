# E107 Copy33 and bounded373 candidate trace conversion

Session: `sess-20261211-2248-l8f5`.

This packet contains **offline candidate data**, with no new Lean execution,
kernel verdict, stock acceptance, or registered theorem claim. The original
certificate, solver, geometry, packed-row bridge, Base91 decoder and A639
proof authors retain all credit. This session converts existing certificates
to the already available canonical R2 trace interface; it adds no solver API.

## Result

`cases.json` contains the requested array of 34 cases: all 33 original Copy
packets and case 373. Every large integer is a hexadecimal string. The file
contains 1,633 learned rows, 69,188 resolution cuts, 57 predicted chunks and
80 blocks. Every final clause is empty, every trace starts at id 9552, and
every original/new cut comparison succeeded. No parent references a future
row. `obstructions.json` is the empty list.

The 33 Copy packets contribute 134 learned rows and 8,000 cuts. Their expanded
parents fit the canonical 14-bit parent / 9-bit count format. The largest
predicted Copy clause has six literals. Base91 replay observed no short copy
slice, padded refill or over-width digit pair.

Case 373 contributes 1,499 rows and 61,188 cuts. Its original 24 predicted
chunks and 47 block boundaries are preserved exactly: 46 blocks of 32 words
and a final block of 27. The final empty clause is id 11050. Every original
explicit orientation/pivot cut agrees with the canonical automatic cut.
Only those now redundant orientation/pivot fields are removed from words.
Every used predicted row decodes identically with the original fuel 72 and
the canonical fuel 128.

Indices 60, 63 and 905 also have parent-owned support conversions. They are
explicitly listed as overlaps in the receipt; a later assembly must choose
one independently checked trace for each index. This packet does not silently
replace another conversion or assert a complete 990-case assembly.

## Source authentication and method

The converter requires the exact original 144-module input manifest, SHA256
`44a22993bc644ab85180123fa41441a085fb7c6cfe795a9dceea99cde6edbfcb`.
It checks each original module's byte length, SHA256 and Git blob id before
parsing. `conversion-receipt.json` records its immutable repository, commit
and path; the common CopyCore and BoundCore dependencies are included in
each case's provenance.

The accepted canonical R2 source is required verbatim: 322,946 bytes, SHA256
`0b7a5bee434d46ccdf614e83a20e36f368a5b49abaf551540556b6de75570a39`,
Git blob `a886cd9b3bd214dbc45461a2d125921943bc177d`. Its exact packed
9538-row base and 990-word table supply every case's original fourteen units.
The two R2 word tables must match, and CopyCore's table must match them too.
The receipt binds the packed literal, table literal and decoded clause masks.

For Copy packets the script follows the original two-refill Base91 reader,
newest-first history, copied parent slices, `headD 0` behavior and pivot
search. It computes each old resolution step and compares its result with
the canonical A639 `combine` at every cut. Computed rows are encoded in
64-row chunks using sorted nonzero 12-bit signed-literal ids, zero
terminators and identical-cell deduplication within a chunk. Generated
blocks have at most 32 words.

For case 373 it interprets each original 26-bit token's parent, orientation
and pivot, compares the cut with canonical `combine`, and checks the result
against the unchanged original predicted row before converting the token.

A separate consumer then decodes the final JSON's 14-bit words and predicted
chunks, replays them against the canonical base and units, checks every
learned row, and checks the final empty clause. This remains an ordinary
Python calculation. Only later genuine Lean checks can make the generated
equality proofs authoritative.

## Reproduce

With the authenticated references under `../packet/reference/`, the manifest
at `../packet/inputs.json`, and the accepted R2 at
`../interface/accepted-r2-original.lean`, run:

```sh
python convert_copy_and373.py > conversion.stdout 2> conversion.stderr
```

The script accepts explicit `--inputs`, `--reference`, `--canonical-root`
and `--out` paths. It reads only those inputs and writes candidate JSON and
receipts in the chosen output directory. It never invokes Lean or accesses
the network. The saved invocation exited 0; its raw stdout and empty stderr
are preserved. Source pins, output hashes, per-case decoder observations,
cut counts, block lengths, final ids and encoded-word/mask hashes are in
`conversion-receipt.json`.

Any mismatch yields a precise obstruction and a nonzero exit status. An
input authentication failure also exits nonzero. No failed case is emitted
as a successfully converted candidate.
