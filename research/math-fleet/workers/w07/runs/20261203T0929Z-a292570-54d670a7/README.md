# A292570 R1 H1 — w07 research

The original official checker accepted the complete Lean proof of A292570 R1 H1 on 2026-12-03 at 10:42:21 UTC. The run exited 0 after 371.965 seconds and reported exactly `propext`, `Classical.choice`, and `Quot.sound`. All 3,265,920 ten-digit pandigital inputs have a ten-digit pandigital partner whose ordinary sum contains every decimal digit. Independent final source, Git-object, and receipt review passed. Upstream publication and merge remain separate and unconfirmed.

The accepted file is `proofs/oeis-a292570.R1.H1.lean`, 129,403 bytes, SHA-256 `ea590bfb3388d62251b254f12443dc2ec68d7a9e5cba744b8d5bf5ba21935a69`. Its raw verdict and exact-input receipt are in `receipts/20261203T103609Z/`; independent final review is `review/final-verdict.json`. The clean local submission commit is `ef25850d294d489f8b86d4dac47ac1ca8b1a6c1f`, based on canonical main `046b32a820cf98ee1e2fcd91ce8d3ca2dfc50d3e`, with only the proof file added.

## Exact scope

The target is `OMA.R_oeis_a292570_R1.H1`, imported from the already merged reduction `OMAReductions.R_oeis_a292570_R1`. It quantifies over `N < 10^10` satisfying the original `OMA.S_oeis_a292570.IsPandigital N`. The witness `M` must also be pandigital and below `10^10`; `N + M` may have eleven digits. This work does not establish R1 H2 or the unbounded parent conjecture.

The statement and reduction Git blobs are respectively `e1837d2a2bb534af8a806c5914de81e70b91823f` and `5d225c5b30b11e79ee6a1dfec9b54d2ed47b0177`. The existing checker checkout is pinned at `a863f1f4d19cd28d108a7c9d19934c556da2caff`.

## Certificate and proof structure

Each of the 1,784 templates associates an input digit with a partner digit and an incoming carry. The partner map is a permutation. Adjacent decimal columns must have matching outgoing and incoming carries. Ten start masks, one hundred adjacency masks, and ten finish masks encode these conditions. A surviving template supplies the actual partner.

The Lean proof first shows that an input below `10^10` is a permutation of the ten digits. It proves the carry identity for the value of a digit list and validates the template rows and mask meanings. The current complete checker partitions digit orders into 252 choices of five low digits and five high digits. Packed 1,785-bit lanes check many suffixes simultaneously, with a sentinel bit to witness a nonzero compatible-template intersection. A generic no-carry arithmetic argument connects this fast calculation to ordinary bit-mask intersections. Closed arithmetic checks use `decide +kernel`.

The first diagnostic measured 5.01 seconds for a direct three-digit prefix, 8.2 seconds for a scalar five-digit split, and 986 milliseconds for a packed split. The direct method's projection exceeded the official 30-minute limit; it was never submitted to a full official run. The accepted packed proof's complete official run took 371.965 seconds. Its 1,024 possible split keys are grouped into 64 closed checks; only 252 keys have two five-element halves.

`generator/` contains the deterministic search, compact raw templates and author replay. `review/` contains separately written exhaustive decimal verification and an audit of the actual emitted Lean constants. Both ordinary replay algorithms cover every input. Computational verification is not substituted for Lean acceptance.

`assemble.py` combines the named source parts and records their hashes. `run_official_check.py EXPECTED_SHA256` bound the reviewed final source to the unmodified official run. The first run, `20261203T103015Z`, was rejected for a generated dispatcher indentation error. Its exact source, metadata and raw rejection are preserved. The accepted correction changed only 126 leading-indentation lines; no mathematical or numerical data changed.

## Ownership and publication

[Research claim #29](https://github.com/tharunekam/math-work/issues/29) identifies w07 generation16 and target generation1. The exact fleet lease is maintained through the coordinator. The desk request returned HTTP404 before issuing any lease: its claim route needs a separate shared step-list record, while the public target detail falls back to the merged Lean reduction. No external desk lease or forced claim is asserted.

Official acceptance and independent final review are complete. The proof must now pass fresh filing-priority and competing-submission checks through the coordinated publisher before the upstream PR is opened. Upstream completion is recorded only after an actual canonical merge. The separately accepted A265733 H1 packet remains with that publisher and is not superseded by this research.
