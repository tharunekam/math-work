# Sieve-normalized wheel searches

The conditional prime-density heuristic assigns each feasible shifted residue a multiplier `M/phi(M)`. To account for a shift entering partway through an interval, its weight also reflects the fraction of allowed integers for which the residual is at least three. The search approximates the reciprocal logarithm at the midpoint of the eligible residual interval. Each weight is rounded to units of 1/64. The normalization factor uses units of 1/1,000,000, rounded down. All final reported prime counts use fully eligible shifts and the deterministic primality check.

The high-band run covers 500,000,000,000,001 through 1,199,999,999,999,999 within the generated terminal progressions. Every one of the 7,000 starting and 65,000 terminal wheels is stored in the compressed tables. Each terminal row records its modulus, totient, raw shift count, weighted shift mass, both normalized scores and its number of interval members. The search tested 6,602,890 distinct integers after removing duplicates. It rediscovered the previously certified three-shift value 923,076,444,540,835. The other tested integers had at least four distinct prime shifts. The other three logged runs reached the same lower cutoff of four throughout their tested candidates.

Use `python3 audit_normalized_scores.py .` to recalculate every stored normalization, arithmetic-progression membership count, and the subset of shift masks named in the audit output.

To recreate the high-band run, compile the two files with `g++ -std=c++20 -O3 -march=native`. The following commands assume the binaries are named `starts` and `search`.

```sh
python3 endpoint_weights.py 500000000000001 1199999999999999 > weights-replay.tsv
./starts 1199999999999999 1921 1938 50000000 127 7000 weights-replay.tsv > starts.json
python3 -c 'import json;print("\n".join(" ".join(map(str,r)) for r in json.load(open("starts.json"))["leaders"]))' > starts.tsv
./search search 500000000000001 1199999999999999 1921 1938 starts.tsv 65000 3 97 4 weights-replay.tsv trace.tsv
```
