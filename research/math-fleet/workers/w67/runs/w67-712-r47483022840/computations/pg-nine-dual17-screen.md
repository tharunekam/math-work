# Budget 17: conservative nine-defect integer dual screen

At most 17 noncollinear old extras must cover every old five-row whose contained PG triples are all deleted. For each deleted mask D in the preceding conservative nine-defect roster, denote those five-rows by R(D). A nonnegative integer weight w(q) on R(D) with total W and maximum load B = max_t sum_{q containing t} w(q), over all 234 noncollinear triples t, proves impossibility whenever W > 17 B. Indeed any hypothetical cover by at most 17 extras has total load at most 17 B, while coverage and nonnegativity imply total load at least W. The LP is only a proposal mechanism; neither numerical optimality nor solver status can certify an exclusion. The independent verifier reconstructs the rows and all triple incidences, uses unbounded Python integers, validates each certificate, checks its orbit count against the input, and removes each excluded seed exactly once.

Input: the 99,659 retained classes / 544,723,972 labelled masks of pg-nine-budget17.md, raw input SHA256 b03d3698029e74d38b99d7037ec5ab063a5552749126b73e3549ff36243a38be. Ordering is descending number of rows then increasing mask. Completed chunks (half-open indices): [0,1000), [1000,6000), [6000,16000), and [36000,43000), [43000,50000), [50000,57000), [57000,64000), [64000,71000), [71000,78000), [78000,85000), [85000,92000), [92000,99659). Each exited 0. The invocation [16000,36000) timed out, with child exit not captured; only its 8,378 complete JSONL certificate records were used, after independently verifying all of them. The unrecorded/non-certified cases are retained. No claim of completed LP coverage of the timed-out slice is made. All completed chunks reported zero solver failures.

Independent verifier exited 0. Actual final stdout:
```
total 55300 excluded labels 304363332 remaining 44359 remaining labels 240360640
```

The filtered roster retains every unexcluded seed with its original orbit and status. Thus a hypothetical feasible twelve-defect mask has every nine-subset in the projective orbits of these 44,359 representatives (conditional on predecessor completeness and the cap budget). This is a necessary-condition native result, not complete twelve-defect exclusion, unrestricted five-clique extremal bound, a kernel-registered result or explicit limiting density.

Sources:
- nine-dual17.py Git blob 8356f9859c5332e4a0512bf8180e3702b492a400; SHA256 061c436ae8ee3fdc5034314d626a4d73b2cea5f934f1bfe51131ce4cfde5991c.
- verify-nine-dual17.py Git blob ee827051dad5edb9c9e085d0d8bdb43769a3f5f6; SHA256 5c3352dba4efb6e9ddf4af5726d1e914cdb169fecab19c3cb11e73a5c81ec59a.
- pg-nine-dual17-verify.stdout Git blob cb1549cf797fae9ba229162e26306e270b2ee1eb; SHA256 9b149eea277a79038f60673c3abe005bd03cfdebdf93d23003e1c0a4879588dc.
- nine17-filtered.stdout Git blob 4976d2759a3ed2b216bb73d8f8c064c4c4cacb3b; SHA256 1c76efde766cca212d562a736e54f3a963effba67c3440ef168305146f823259.
- Local raw archive w67-budget17-nine-dual-receipts.tar.gz, SHA256 0d202fcfc42dfd5aa8d204e1814ed3233092cca7cbb05a6250e132aa983c40d6. Includes original native input, full certificates, actual stdout/stderr and captured exits, timed-out invocation record, independent verifier, filtered roster, and SHA256SUMS. Large raw streams are not uploaded to GitHub.

Next: extend the conservative roster to ten defects, keeping all unresolved classes; continue through twelve. The existing pinned checker requests are still queued; this computation is native, not a new Lean verdict.
