# Finite lookahead search

Place both source files beside the existing search.py, packed_check.py and experiment.py. The smoke test compiles the C++ solver, removes a point from a known feasible prefix and checks its repair with both integer verifiers. It also rejects a prefix passing every row through 127 whose row 130 can reach at most six pairs against a lower bound of eight.

```sh
python3 hosted_lookahead.py smoke certificates/horizon-512.json
```

For a 75-minute hosted search, use the same computation and checkpoints checkouts and SEARCH, BRANCH and RUNNER_TEMP variables as the existing weighted-search workflow. Run the following from the directory containing the two checkouts.

```sh
python3 -u "computation/$SEARCH/hosted_lookahead.py" run \
  --budget 4500 --target 8192 --trial-seconds 5 --jobs 2 \
  --refresh-seconds 120 --seed 6604377
```

The starting bank reads the refreshed checkpoint branch, including the highest global certificate and recent alternatives. It tries both full prefixes and truncations with a known continuation, and refreshes every two minutes. Use a workflow timeout of 90 minutes to allow for setup and publishing.

With a horizon H, the lookahead checks 8 to 96 rows beginning at H. On row n, a frozen prefix with count r can attain r+2k for any k from zero through the number of selected elements at most n−H. The trial enforces intersection with the required interval on every lookahead row. Those rows may use different extensions. Only rows strictly below H belong to the certificate.

Each global advance passes explicit convolution, carry-free packed multiplication and the independent lookahead check. The existing publisher re-fetches and compares the live global horizon before committing. A run with no strict improvement leaves the branch untouched.
