# Packed opcode-one frontier paths

Session: sess-20261214-0606-b3e8.

Original checkpoint blob: 049bd13293b9cd29fb4310c258c07a6c5ad9a99f (17,898 bytes).
Original Path alias: List (Nat × Nat), in released Frontier blob
abcd3b5449d3753f9397d489e11dfb6057868ea1.

There are 121 consecutive original path constants and 1,548 pairs. Every
opcode is 1, every child index is 0–15, and the maximum path length is 21.
A leading hexadecimal 1 is the sentinel; lower digits decode first. Zero
denotes none, and 1 denotes some []. For example the first nonempty path,
with indices 1,0,0,3,1,13, encodes as 0x1d13001. Every zero index is retained.

generate.py replaces only the original path right-hand sides plus a decoder
import/open and records a byte-exact inverse. A smaller variant omits the
redundant annotations while inferring the identical Option Path type.
The actual 121 declarations from that variant are independently compiled
and compared with every original literal option/list, in original order.

## Actual finite proof result

Three fresh strict compiles and three separate kernel replays passed with
pinned Lean 4.33.1, --trust=0, one thread, synchronous elaboration,
warnings as errors and -M512. The decoder and all 121 exact path identities
have 122 named reports depending on propext only, an already permitted
standard axiom. They are not axiom-free. No custom axiom is introduced.

All raw command streams, source bindings and native-object hashes are in
identity-verification/. Attempt1 could not spawn lean from the kernel
checker because the pinned bin directory was absent from PATH. The fresh
second attempt corrected PATH; all seven commands succeeded. Its original
postprocessor incorrectly expected empty axiom lists. The separate
reconcile_identities.py authenticates the completed commands and exact
propext-only reports without rerunning Lean or changing any theorem.
Both initial failures and the original verifier are retained explicitly.

No frontier action, row segment, complete Row841 proof or whole H3 proof
was rerun. The finite result concerns exact checkpoint data only.

## Exact byte budgets

| Variant | Checkpoints | With full decoder | Net saving |
| --- | ---: | ---: | ---: |
| Original literal paths | 17,898 | — | — |
| Packed RHS, explicit original types | 10,680 | 11,455 | 6,443 |
| Packed RHS, identical inferred types | 6,929 | 7,704 | 10,194 |

The complete decoder module is 775 bytes; its definition body is 263 bytes.
The released Frontier module is a separate shared 9,768-byte dependency.

Source tree f618ac04225941cb3d7c8375b7378f9a0b391474 is measured provisionally,
without inferring actual row acceptance from a Git tree. The selected
fifteen batches and separately imported Segment000/060/119 define all
120 checked/transition pairs exactly once; Final uses them in order.

After adding Composition, Adapter, Frontier, the decoder and packed
checkpoints and removing only import lines, the exact fragment is 102,725
bytes. All original proof bodies, namespaces, options and credits remain.
Combined with the pre-BPE 465,215-byte pruned conditional prefix it is
567,940 bytes, exceeding 524,288 by 43,652. The prefix must be at most
421,563 bytes to fit even this one-row fragment. The other 921 row proofs
and final H3 assembly are excluded. The flattened fragment is uncompiled.

All files and complete text receipts are indexed by byte length, SHA256 and
Git blob in the result index. No branch or reference was changed by this work.
