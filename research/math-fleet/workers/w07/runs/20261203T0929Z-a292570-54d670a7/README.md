# A292570 R1 H1 — w07 research

The computational certificate is complete. All 3,265,920 ten-digit pandigital inputs have an explicit ten-digit pandigital partner whose ordinary sum contains every decimal digit. A complete Lean draft has been assembled and passes the original static submission linter. Lean compilation and the official kernel verdict are still pending; this is not yet an accepted submission.

## Exact scope

The target is `OMA.R_oeis_a292570_R1.H1`, imported from the already merged reduction `OMAReductions.R_oeis_a292570_R1`. It quantifies over `N < 10^10` satisfying the original `OMA.S_oeis_a292570.IsPandigital N`. The witness `M` must also be pandigital and below `10^10`; `N + M` may have eleven digits. This work does not establish R1 H2 or the unbounded parent conjecture.

The statement and reduction Git blobs are respectively `e1837d2a2bb534af8a806c5914de81e70b91823f` and `5d225c5b30b11e79ee6a1dfec9b54d2ed47b0177`. The existing checker checkout is pinned at `a863f1f4d19cd28d108a7c9d19934c556da2caff`.

## Certificate and proof structure

Each of the 1,784 templates associates an input digit with a partner digit and an incoming carry. The partner map is a permutation. Adjacent decimal columns must have matching outgoing and incoming carries. Ten start masks, one hundred adjacency masks, and ten finish masks encode these conditions. A surviving template supplies the actual partner.

The Lean proof first shows that an input below `10^10` is a permutation of the ten digits. It proves the carry identity for the value of a digit list, validates the template rows and mask meanings, and then checks all legal digit orders by recursive enumeration split into three-digit prefixes. Closed arithmetic checks use `decide +kernel`.

`generator/` contains the deterministic search, compact raw templates and author replay. `review/` contains separately written exhaustive decimal verification and an audit of the actual emitted Lean constants. Both ordinary replay algorithms cover every input. Computational verification is not substituted for Lean acceptance.

`assemble.py` combines the named source parts and records their hashes. `run_official_check.py EXPECTED_SHA256` is prepared to bind the reviewed final source to one unmodified official run. Its existence is not evidence that a run occurred. Raw checker output and receipts belong in `receipts/`.

## Ownership and publication

[Research claim #29](https://github.com/tharunekam/math-work/issues/29) identifies w07 generation16 and target generation1. The exact fleet lease is maintained through the coordinator. The desk request returned HTTP404 before issuing any lease: its claim route needs a separate shared step-list record, while the public target detail falls back to the merged Lean reduction. No external desk lease or forced claim is asserted.

After exact official acceptance and independent final review, the proof must be prepared on a clean branch based on current `lefttosolve2/open-math-agents:main`, checked for existing and competing submissions, and sent through the coordinated publisher. Upstream completion is recorded only after an actual canonical merge. The separately accepted A265733 H1 packet remains with that publisher and is not superseded by this research.
