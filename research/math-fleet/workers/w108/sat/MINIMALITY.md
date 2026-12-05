# A deletion-minimal subsystem of the W108 sign constraints

There is an unsatisfiable subset of 2,504 clauses in the 146,335-clause encoding of the specified Erdős 107 leaf. Every one of the 2,504 single-clause deletions has a satisfying coloring of the 560 increasing triples. This establishes minimality under deletion within this subset. The smallest possible unsatisfiable subset of the full encoding is unknown here.

| Constraint | Clauses |
| --- | ---: |
| Fixed triple signs | 7 |
| Four-point packet rules | 207 |
| Excluded all-true five-point chains | 526 |
| Excluded all-false six-point chains | 529 |
| Excluded joined (4,4) chains | 548 |
| Excluded joined (5,3) chains | 687 |

The manifest indexes each original clause against `finite_case.generate()`. CaDiCaL 2.1.2 refutes the selected clauses. The independent checker replays 81,556 unit-propagation hints in 4,218 derived clauses ending in the empty clause. The same manifest contains 2,504 explicit colorings, one for each deletion. An independent bitwise check evaluates every clause under every coloring and verifies the corresponding clause is the only one that coloring violates.

Run both checks from this directory. The first requires the CaDiCaL version distributed with Lean 4.33.1.

```sh
python replay_alternate.py minimal-2504.json /tmp/w108-minimal-replay --cadical cadical
python verify_deletion_witnesses.py minimal-2504.json
```

The accepted Lean file uses a different certificate with 3,451 original clauses and only 59,220 propagation hints. The subsets illustrate the tradeoff between reducing the number of geometric assumptions represented in the certificate and reducing the amount of work needed to derive its contradiction.
