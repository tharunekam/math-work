# Fixed-parameter completion search

This is reproducible exploratory Python tooling, not a Lean proof. The completed finite grid recovered exactly the five known controls and no additional candidate. It makes no statement about parameters outside the grid and no novelty claim.

## Recorded run

| Parameter | Exact range or policy |
| --- | --- |
| Binary exponent `a` | 1 through 72, inclusive |
| Repeated background `c` | Empty background, one component, or two components with distinct odd prime bases |
| Permitted bases | 3, 5, 7, 11, 13, 17, 19, 23, 29, 31 |
| Exponent of each repeated component | 2 through 8, inclusive |
| Background size | `c <= 10^10` |
| Number of backgrounds | 1,001: empty + 64 single-component + 936 two-component |
| Number of parameter pairs | 72,072 |
| Factorization | SymPy 1.14.0 `factorint`, limit 10,000, ECM disabled, 2-second timeout per uncached factorization |
| Accepted prime certificates | Independent `sympy.isprime(p)` with `p < 2^64` only |
| Controller and worker budgets | Requested 45-second controller batches; a worker at least 40 seconds old is restarted before another factorization |

The full grid finished in one **9.446252-second** batch. All 442 cached integer factorizations were complete, with every resulting prime factor below `2^64`. Inputs themselves may exceed `2^64`; the restriction applies to the certification of individual factors. No large-prime certificate mechanism is implemented.

| Outcome | Count |
| --- | ---: |
| Found candidates | 5 |
| Rejected by recorded arithmetic criteria | 72,067 |
| Inconclusive | 0 |
| Pending | 0 |

Pre-screening the background alone excluded 388 cores, covering 27,936 parameter pairs. The complete breakdown is:

| Reason | Parameter pairs |
| --- | ---: |
| Odd square in the background successor product, outside the repeated support | 27,864 |
| Background successor valuation exceeds a repeated-prime budget | 72 |
| Square in the reduced residual numerator | 39,011 |
| Forbidden prime in the reduced residual numerator | 2,568 |
| Even reduced residual numerator | 2,552 |
| Exact successful residual | 5 |

Every found candidate was reconstructed from distinct certified prime factors and independently checked using the full product `sigma_star(n) = product(p^e+1) = 2*n`:

| `a` | `c` | `n` |
| ---: | ---: | ---: |
| 1 | 1 | 6 |
| 2 | 1 | 60 |
| 1 | 9 | 90 |
| 6 | 1 | 87,360 |
| 18 | 625 | 146,361,946,186,458,562,560,000 |

## Algorithm and safeguards

The program stores the reduced ratio `A/B` as signed integer prime valuations for

`A * product(p+1) = B * product p`,

starting with `A=(2^a+1)*sigma_star(c)` and `B=2^(a+1)*c`. Each positive valuation forces a simple prime. A surviving factor two, repeated positive valuation, or forbidden prime is an obstruction. The largest forced prime `p` is removed by adding the exact factorization of `p+1` and subtracting one occurrence of `p`. Each step separately checks that its valuation update agrees with exact integer gcd reduction, and that selected primes decrease strictly.

Any incomplete factorization, timeout, or unverified cofactor at least `2^64` produces `INCONCLUSIVE`. A probable-prime result above the supported deterministic range is never accepted. The unknown output is explicitly empty for this particular grid. The mathematical requirements and existing upstream antecedents are documented in `FixedParameterCompletion.md`.

## Validation

`validation.json` records all five prescribed controls, independent refactorization and divisor-product replay for each, plus **480 exhaustive oracle cases** with coefficient `A=1..15` and `B=1..32`. The oracle enumerates all permitted finite prime sets and compares their exact rational products with the solver. Guards for unresolved composite and large unverified cofactors were also checked.

`integrity.json` records a separate replay of the result files: all 1,001 backgrounds and 72,072 parameter outcomes, all 442 factorization records, all five candidate traces and divisor products, and thirteen representative rejection certificates. These are Python arithmetic checks; no Lean acceptance of the search results is asserted.

The first validation attempt caught a historical decimal transcription missing the leading `1` in the fifth known example. Exact multiplication of its prime factors gives the value in the table above. The corrected program passed all controls. The earlier aborted attempt remains visible in `batches.jsonl` under its earlier source hash; the final validation and grid use the source hash below.

## Reproduce or resume

From this run directory, use Python with SymPy 1.14.0:

```bash
python completion_search.py --mode validate --max-seconds 45
python completion_search.py --mode run --max-seconds 45
```

Repeat the second command if a batch yields. Cache entries, completed core records, and the current partial core are saved for resumption. An unfinished case at the overall batch deadline is left pending; it is not classified as rejected. The program requires the identical source hash and grid configuration when resuming an existing manifest. To reproduce from an empty output directory, add `--output-dir completion_results_fresh` to both commands.

## Output files

All outputs are under `completion_results/`:

- `manifest.json`: exact bounds, versions, source hash, and factorization policy.
- `summary.json`: coverage, counts, and every found candidate.
- `core_results.jsonl`: every core and all exponent outcomes. A pre-screened core has an explicit `all_exponents` interval; otherwise `cases[a]` contains `[F|R|I, reason, forced_prime_count]`.
- `core_results.jsonl.gz`: deterministic gzip of the same full JSONL, with `mtime=0` and no original filename.
- `factor_cache.jsonl`: exact integer factors, reconstruction checks, certification status, and effort metadata.
- `candidates.jsonl`: all five candidates, complete forced-prime traces, and divisor-product replays.
- `rejection_examples.json`: thirteen representative arithmetic rejection certificates.
- `unknowns.jsonl`: every inconclusive result; empty in this run.
- `validation.json`, `integrity.json`, `batches.jsonl`, and `progress.json`: validation, integrity, execution history, and resumable state.
- `artifacts.json`: file sizes and SHA-256 hashes.

## Frozen source and archive hashes

Program `completion_search.py`:

`ecbd0b0141660dc13ff2b91873e33431821efce1205e56862b17c8bc718efe05`

Uncompressed `core_results.jsonl`, **2,232,117 bytes**:

`b85f209f274ac1c95f048ebb013656390d4cccd865a7d281056f146022f487e0`

Compressed `core_results.jsonl.gz`, **98,963 bytes**:

`af4201c586ace66330aa45f5362570ef79b096584578a77c184dc2a9bb4641fb`

The original JSONL is retained locally. The compact gzip contains the complete table for publication. Completion of this bounded grid does not prove finiteness over unbounded binary exponents, larger repeated backgrounds, additional repeated components, or unrestricted unitary perfect numbers.
