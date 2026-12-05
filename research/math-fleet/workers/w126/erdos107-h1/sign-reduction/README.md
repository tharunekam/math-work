# One fixed sign suffices for the W126 finite chain disjunction

Keep the original packet conditions, both monochromatic exclusions and the negations of the two joined configurations on the 16 ordered labels. Prescribe only the positive sign of (7, 9, 10). The resulting instance of 35,745 clauses on 1,040 variables is inconsistent. Its LRAT refutation contains 542,323 additions. An independent C checker accepted the complete 130,608,104-byte trace and its empty clause. The variant also fixing (6, 7, 9) was checked separately.

On Linux, the following command rebuilds the exact CNF and streams the deterministic proof through the independent checker. Compare its two SHA-256 values for the CNF and the trace to `one-positive-sign.json`. CaDiCaL is release 2.1.2, source commit 3ff42f04384489916f017acd6d5e7cbfa7257be7. The C checker source `lrat-check.c` has SHA-256 bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95. Solver flags, counts, checker output and exit codes accompany the result.

```sh
python3 replay.py ../geometric_cnf.py /path/to/cadical /path/to/lrat-check 6
```

This is a reproducible strengthening of the finite argument. The exact submitted-theorem signature and its independent Lean acceptance are tracked on the worker branch.
