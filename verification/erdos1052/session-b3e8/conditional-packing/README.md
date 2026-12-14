# BPE representation of the verified pruned conditional prefix

Session `sess-20261214-0606-b3e8`.

This is a **separate, uncompiled source candidate**. Its pure Nat decoder and certificate expressions come from the reviewed numeric-packing package. Numeric-only run 49250686633 has its own actual success receipts; those receipts do not certify this integrated candidate. Successful results for an earlier suffix representation do not certify this candidate. It still requires strict compilation, independent kernel replay, the exact conditional H3/RowsClosed contracts, all 24 original literal table equalities and all named axiom audits.

The generated file contains **458,717 UTF-8 bytes**, saving **6,498 bytes** from the independently compiled 465,215-byte pruned prefix. It leaves **65,571 bytes** below the 524,288-byte source limit before any row-closure assembly is added. This is complete source-file accounting, distinct from the numeric plan's narrower expression-and-decoder accounting.

## Exact transformation

The generator replaces the 24 certificate list bodies and supersedes only the representation block added by this session: the 25 suffix helpers, their namespace and their scoped open. It inserts the two pure Nat BPE definitions and their scoped open. It preserves every remaining original non-table mathematical byte, all imports, all global options, all original attribution, every row obligation, the original row-count theorem and the exact `registered_of_rows (closed : RowsClosed)` theorem.

The candidate contains no surviving reference to any retired suffix helper. The 922 encoded values are independently decoded using Python integers and compared, with their exact table partitions, against both the frozen original single-file prefix and the unchanged original numeric core.

## Reversal checks

The generator verifies all three exact inverses:

| Recovered source | Bytes | Git blob |
| --- | ---: | --- |
| Verified pruned suffix prefix | 465,215 | e09a5604247a01fb247f96556a6fc6f68c1eef11 |
| Verified full suffix prefix | 485,623 | b352d97aa02d75ed5c4022551438035499c3a7bb |
| Original prefix with original hexadecimal literals | 497,795 | 8f690ba8a34af414d2b38a0914639c00fdacd6bc |

The second inverse uses the already accepted 40-declaration pruning delta. The third reconstructs the original literal bodies from decoded integer values, then checks the entire original file byte for byte. The frozen input identities and all measured block/body sizes are in `manifest.json`.

## Independent literal contracts

`build_contract.py` reads only the frozen original prefix. It independently constructs the exact registered conditional theorem type, the full universal definition of `RowsClosed`, the 849 ordinary and 73 six-hole row counts, and 24 equalities to original literal tables. It emits 27 fully qualified axiom reports. The generated 177,550-byte contract is bound in `contract-source.json`.

The declaration statements, proof commands and module documentation are the same as the successfully compiled documented suffix contracts, with only the imported module and the contract namespace renamed. This is a source correspondence, not an inherited Lean verdict.

## Reproduce source checks

Run `python3 generate.py` with the seven explicitly named inputs: `--pruned`, `--base`, `--pruning-delta`, `--original`, `--core`, `--helpers` and `--tables`. Omitting `--output` and `--manifest` performs all checks without writing files. All input bytes, SHA256 values and Git blob identities must match the manifest.

Run `python3 build_contract.py --original /path/to/H3Prefix0366.lean` for the independent contract check. Optional `--output` and `--manifest` arguments save its exact artifacts.

No new Lean command was run to prepare this packet. It supplies zero concrete row closures and makes no complete-H3 or stock-checker claim.
