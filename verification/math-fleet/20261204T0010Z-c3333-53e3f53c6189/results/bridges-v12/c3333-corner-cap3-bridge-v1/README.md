# What the corner catalog's 2,017 counter clauses enforce

For the exact standalone corner CNF, a choice of its 289 hole bits can be extended to satisfy rows **53,841–55,857** precisely when it contains at most three true bits. This is a finite-state verification of the saved rows. It does not infer a packing from a hole vector, assert the catalog refutation in Lean, or check the full A214294 target.

The checker reads the original CNF member from the retained certificate archive, verifies its SHA-256, and matches every clause and variable number in the slice. The hole IDs are 1153–1441. Each position has three auxiliary bits (1442–2308 in total), representing the thresholds “at least one, two, three” in the inclusive prefix.

For soundness the verifier allows **all eight** auxiliary masks at each position, including noncanonical ones. A transition exists exactly when the actual local clauses evaluate to true. It keeps the complete set of reachable pairs (count class, mask), starting with zero holes. Counts of four or more share one class: further bits cannot reduce the count. No reachable pair ever has that class. For completeness each possible next bit that preserves the cap has a specific witness: set the three flags to the corresponding prefix thresholds. Checking both local possibilities at every reachable prefix count proves this construction for all input strings by induction. This accounts for 4,023,170 admitted vectors, including 3,981,264 of weight exactly three. These counts concern only the counter slice.

As a sensitivity check the verifier removes just the final overflow clause in memory. It then finds a reachable four-hole vector. This leaves the saved input unchanged.

To reproduce from the recovered workspace, run:

```sh
python3 -B c3333-corner-cap3-bridge-v1/verify.py | cmp - c3333-corner-cap3-bridge-v1/VERIFIED.json
```

Input: `c3333-catalog-review/certificate-bundle.tar.gz`, member `catalog-proof.cnf`. Its 722,828 uncompressed bytes have SHA-256 `7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839`. The separate catalog RUP proof uses the original 56,519 clause numbers, not the smaller reindexed core.
