# Reachable graph-growth instructions

Mark reversal removes whole rows from the five packed graph certificates. Each remaining ordinary row consults a small table of growth-program addresses. Following those addresses recursively gives the subgraph of instructions needed for that source.

| Mark distance | Original instructions | Retained instructions | Child references checked | Candidate UTF-8 bytes |
| --- | ---: | ---: | ---: | ---: |
| 2 | 16926 | 14031 | 25538 | 445573 |
| 3 | 19077 | 15748 | 29619 | 464858 |
| 4 | 18952 | 13175 | 24487 | 402816 |
| 5 | 16213 | 10654 | 20051 | 327424 |
| 6 | 5551 | 3833 | 6893 | 185279 |

Every new address preserves the opcode, local labels and ordered list of child addresses under the old-to-new renumbering. The replayer decodes the emitted Lean tables again and compares every root and every translated child. All five target statements match the corresponding registered source line exactly. The distance-two, -three and -four candidates retain the original spanning-subgraph reduction and its independent-high-vertices assumption inside that reduction.

The independent numeric traces are in `checker/growth-bank-sizes.json`. The five exact byte identities are in `checker/reduced-near-manifest.json`. To reproduce, run `python3 search/assemble_reduced_near.py . --output /tmp/w402-reduced` from the worker directory. This builds candidate sources for the stock checker. The six previously signed files are separate and unchanged.

A separate experiment allowed copies to use later row numbers and recomputed an acyclic dependency order. Across 27,966 later embeddings, local improvements brought distance six to 10,622 extensions, compared with 10,851 for six strictly decreasing reversals. This change would require a new rank proof and thirteen forward references. The submitted checker candidate uses the decreasing rule.
