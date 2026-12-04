# Kernel-checked rank certificate pilots

Two real high-exponent subtrees pass the existing `SevenHighStrong.sharpCheck`
after reconstruction from rank-only payloads. Each fixture establishes three
separate facts with `decide +kernel`: the sentinel is exactly consumed,
the reconstructed preorder observation has exactly the expected bound,
window and ordered child primes at every node, and the root's ordinary
Strong checker returns true with no cut holes.

| Input subtree | Nodes | Previous comparable payload | Rank payload | Fixture compile | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Existing High, window 4 | 15 | 372 bits, unsplit exact varints | 29 bits | 22.034 s | 946,404 KiB |
| Archived v9 node 9085, window 16 | 8 | 78 bits, original quantized fields | 15 bits | 14.040 s | 917,612 KiB |

These figures exclude one terminal sentinel per complete stream. The earlier
three-chunk High encoding used 376 bits because its parent contains two cut
holes. The rank comparison here uses the same original tree without cuts.
The two numerical payloads with sentinel are respectively `1028502674` and
`61092`. Code, external fixture sources, and all dependency identities appear
in `fixtures.json`, `rank.receipt.json`, and `replay.json`.

The generic decoder itself compiled in 6.027 s. All six fixture theorems
reported only `propext` and `Quot.sound`. Four separate kernel computations
exercise the rank-5 gamma escape, a multi-bit gamma escape, explicit zero,
and a nonzero explicit mantissa/exponent, since the real pilot trees have
only low-degree rank nodes. Those four proofs have no axioms. All compiler
runs used Lean 4.33.1, one thread, a 2 GiB Lean memory limit and warnings as
errors. No native proof evaluation or new axiom was used.

## Decoder contract

The format is taken from `generator/rank_cutoff_experiment.py` (SHA in
`fixtures.json`). Degrees below five are stored as that many zeros followed
by a one. A five-zero prefix selects the gamma-coded larger rank or an
explicit cutoff delta (zero or an eight-bit mantissa and six-bit shift).
Bits are consumed least-significant first. If an empty branch passes the
Strong guard at the current cutoff, the zero rank reuses that cutoff.
Otherwise the decoder doubles a ceiling until the rough arithmetic guard
passes, rounds it to the same eight-bit grid, enumerates the sorted unique
surviving prime candidates, and chooses the first omitted candidate as its
cutoff, or the ceiling if there is none. The explicit form bypasses ranking.

The decoder recomputes the literal candidates at the selected cutoff before
recursing. The rough guard, grid, rank decoder and candidate order carry no
mathematical trust: their output is an ordinary `SevenHigh.SharpCert`, and
the original Strong checker independently validates the resulting traversal.
Fuel 64 bounds each pilot's tree depth; 512 doubles bound rough-ceiling
search, and 64 leading zeros bound a gamma field. The Python replay checks
that both authentic inputs remain within those limits. For invalid streams,
these bounded functions may produce irrelevant trees; that does not imply
acceptance by `sharpCheck`.

## Scope and source provenance

The first source is the existing immutable High fifteen-node fixture. The
second is a complete subtree extracted from the frozen v9 archive. Its old
and recoded cutoffs were selected by independently replaying the already
proved Strong arithmetic and checking all original child lists. Its root
changes cutoff from 8192 to 9151 while retaining children 7927 and 8191.
`exactTrace` verifies the values at all eight nodes in Lean. The v9 search
uses additional residue and finite-window bounds that this module does not
import, certify, or assume. Passing this subtree says nothing by itself
about the remaining v9 rows, a full initial-state certificate, or the exact
catalog theorem.

For this pilot, `SevenHighStrongData` is the isolated data-module copy
whose declarations match the source of the verified mathematical Strong
checker. Do not import that staging object and an unsplit mathematical
Strong module that redeclares its definitions in the same Lean environment.
To apply mathematical Strong soundness to arbitrary future rank chunks,
first complete the Strong module split or combine the common data and
soundness declarations once. The earlier original-checker pilot already
verified the opaque-child application pattern after precisely such a split.

## Replay

From this directory, `python replay_rank_fixtures.py` reproduces both
encoded buffers and the complete expected traces from the source fixtures.
After sourcing `lean-env/environment.sh`, `python check_rank_pilots.py`
rebuilds the decoder and both real kernel pilots against the verified light
dependencies. `CodecEdges.lean` is the four-case boundary check; its exact
separate command is recorded in `codec_edges.receipt.json`.
