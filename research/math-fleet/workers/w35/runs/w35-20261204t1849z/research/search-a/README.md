# Exact factor search for four Erdos1052 H1 cases

Assigned exponents: `7321, 7561, 7817, 7841`. The parent worker owns the exact
catalog H1 target. These files are arithmetic search evidence, not a formal
solution or an official Lean checker receipt.

## Reproducible search

`search.py` exhaustively tested `r = 4*q*t + 1` with `r % 3 = 2` and
`r % 5 != 0` through `t = 100000000` for all four exponents. No witness was
found. The exact modular test is `pow(2, 2*q, r) == r-1`.

`search_sieved.cpp` continues the arithmetic progression search after sieving
out candidates divisible by primes at most 10000. It searches for candidate
prime factors; it does not certify primality. Every reported factor is
independently checked in Python. The default residue class is 2 modulo 3;
an optional fourth argument selects residue class 1. Both classes were tested
through `t = 1000000000`, with the already known factor 470461 omitted from
the second search for q=7841. No additional factor was found.

```sh
g++ -O3 -std=c++17 search_sieved.cpp -o search_sieved
python3 search.py --stop 1000000
python3 search.py --start 1000001 --stop 10000000
python3 search.py --start 10000001 --stop 100000000
python3 search_sieved.py --start 100000001 --stop 1000000000
python3 search_one_mod_three.py
```

`search.jsonl` records ranges, exact counts, time, and computational results.

## External factor data

The read-only request and unmodified response are saved in
`factordb-request.json` and `factordb-response.json`. The API route is
`https://factordb.com/rpc`, documented at `https://factordb.com/api`.
Only factor 5 is known there for the first three q values, aside from large
unresolved Aurifeuillean cofactors. For q=7841, 470461 is also listed and was
independently verified to divide `2^(2*q)+1`. It is 1 modulo 3 and cannot be
used as a direct witness for the exclusion hypothesis.

`aur-q*-L.txt` and `aur-q*-M.txt` are exact natural cofactors of

* L = 2^q - 2^((q+1)/2) + 1;
* M = 2^q + 2^((q+1)/2) + 1.

Known factors 5 and 470461 are removed whenever they divide a component.
`cofactors.json` records the removals, exact input hashes, and verified
divisibility by the original `2^(2*q)+1`.

## Current factoring runs

The task-local GMP-ECM executable is `../tools/bin/ecm`. Its source provenance,
archive SHA-256, complete build commands, and logs are recorded under
`../tools/`. The source is the author's official 7.0.4 release archive:
`https://members.loria.fr/pzimmermann/records/ecm/ecm-7.0.4.tar.gz`.

`factor_runs.py` records each complete command, input hash, stdout, stderr,
elapsed time, exit code, and any independently verified divisor. It uses
bounded subprocess timeouts and 128 MB stage-2 limits.

Completed without factors: eight P-1 searches at B1=10000/B2=1000000; eight
P-1 searches at B1=100000/B2=10000000; and 80 ECM curves at B1=10000/B2=1000000,
sigma=1000 through 1009 for each of the eight cofactors. Further work is
recorded in `factor-runs/*.json` and `search.jsonl`; use those receipts for
the live result rather than this checkpoint narrative.

P-1 uses base 3 and preloads the known factor `4*q` of a primitive factor's
multiplicative group order. Base 2 is unsuitable: its order already divides
`4*q` for the whole input, and would yield a trivial whole-input gcd.

```sh
python3 factor_runs.py --method pm1 --b1 1000000 --b2 100000000 --base 3
python3 factor_runs.py --method ecm --b1 50000 --b2 5000000 --seed-start 2000 --curves 20
```

## Known q=7841 closure

`chain_audit.py` verifies the complete successor closure currently known from
470461 and the separately forced 5^4 component. No repeated odd prime other
than 5 appears. Its total forced 5-adic demand is 3, while the available
5-adic exponent is 4. This closure alone gives no contradiction. In
particular, reaching 23 (which is 2 modulo 3) through successor factors is
not enough: the imported exclusion concerns divisors of `2^a+1`, not every
prime divisor of the unitary-perfect number.

No full target has been proved or checked by these computations.
