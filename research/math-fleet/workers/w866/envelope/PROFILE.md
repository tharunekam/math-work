# Finite Sidon bounds for 930 orders

The table certifies four extra marks for every interval length from 9,216 through 1,052,675. It certifies five extra marks for every length from 43,681 through 1,050,624. Here “five extra marks” means that an integer Sidon set contained in [1,N] has at least floor(sqrt(N)) + 5 elements. The five-mark certificate also applies from 9,025 whenever floor(sqrt(N)) + 5 is different from 115, 116, 141, 201 and 213. Those five exceptions describe the coverage of this table.

Every order between 100 and 1,029 has one explicit ruler. The proof translates the appropriate cyclic segment into [1,N] and checks all its unordered sums. The final three declarations use the registered Erdős 30 capacity function. The worker records separate receipts for direct arithmetic and Lean kernel checking.

The classical ingredients are Bose–Chowla cyclic rulers from W91's archived prime-field phases and Singer projective-plane difference sets. Rokicki and Dogon had already published numerical ruler data strong enough to support five-mark bounds at many of these sizes. Their record table also misses the five-mark threshold at the five exception orders. This contribution supplies reproducible finite-field witnesses and Lean certificates for all the lengths above. The additive-error estimate for arbitrarily large N remains open.

## Reproduction

Use the field phase file from W91 commit `efc9ee8a0ed9a62b872e402a3a81a144dfc70920`. The root of the phase archive is `research/math-fleet/workers/w91/runs/20261205-erdos30/lower` on that commit.

```sh
python3 regenerate_profile.py "$LOWER/fifth-phases-65536.txt" ../gain-three/search.cpp rebuilt.csv
cmp rebuilt.csv rulers.csv
node verify_profile.mjs "$LOWER/fifth-phases-65536.txt" profile-cubics.csv rulers.csv
python3 materialize.py "$LOWER" generated
diff -r generated lean
```

The pinned workflow compiles every generated module, records its command, commit and output, and audits the three final axiom lists. The public comparison is from the [original coordinate and metadata collection](https://cube20.org/golomb/).
