# Independent GMP check of the D2-H11 Sidon witness

Build with g++ and GMP, then run the native checker through the resource-limited driver. The packet path in these commands points to the existing D2-H11.json witness.

```bash
g++ -O2 -std=c++17 -Wall -Wextra -pedantic check.cpp -lgmpxx -lgmp -o check
./check --exhaustive
python3 small_oracle.py
python3 run.py /path/to/D2-H11.json pilot
python3 run.py /path/to/D2-H11.json full
python3 run.py /path/to/D2-H11.json corrupt
```

The valid witness has SHA-256 `64f70b6bb4098bdf3a95280dc1d994b92ba0ee7f04168d90ff0b0ff86a118d93`. The driver checks its dyadic bounds and gives the checker a one-GiB address-space limit, CPU soft and hard limits of 118 and 120 seconds, a 120-second wall timeout, and a zero core-dump limit. The corrupted run changes mark index 2 from 3 to 2 in memory and is expected to exit with status 1.

The host used g++ 14.2.0, GMP 6.3.0 and x86-64 Linux. Per-product times and peak resident size appear in the logs. Each full run retains three bucket accumulators and computes its six products sequentially. PROOF.md derives the exact integer equality used in each bucket.

The exhaustive native test compared acceptance and any reported duplicate with direct pair counting on all 4,096 subsets of a 12-point universe. The independent Python oracle also compared all 49,152 radix digits. Both identified the same 463 Sidon sets.

These measurements concern the C++ executable. A full Lean kernel check of the literal 2,049-mark tuple is a separate result.

## Measured results

| Input | Marks | Exit | Wall seconds | CPU user / system seconds | Peak RSS, KiB |
|---|---:|---:|---:|---:|---:|
| pilot | 967 | 0 | 6.996 | 1.851 / 0.198 | 94,040 |
| full | 2,049 | 0 | 59.414 | 20.331 / 3.240 | 641,164 |
| corrupt | 2,049 | 1 | 64.638 | 19.840 / 2.331 | 641,160 |

The corrupted full-length input produced positive gap 1 twice, from 0 to 1 and from 1 to 2.
