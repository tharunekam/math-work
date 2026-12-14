# Generation 98: complete 37-wheel score 117–120 extension

The exact registered target remains open. This extends G97 on the same fixed-inventory interval, without repeating its primality classification. All 66,943 new odd residue classes have been completely lifted and classified (1,725,271 targets). See RECEIPT.json and coverage.json for full counts, verification and limitations.

The primary optimization uses the fact that every late prime q>37 exceeds the number L<=26 of integer lifts. With n=f+lM and shift h, elimination occurs at the unique candidate l=(h-f)*M^-1 mod q if it lies in [0,L). A word mask over lifts therefore implements the exact same sieve using precomputed h*M^-1 mod q. The audit instead uses direct target residues and bitsets over the 792 parity-eligible shifts. These independent methods give identical full streams.

Reproduce from the repository root (G97 sources pinned to parent, G98 files from this checkpoint; compiler C++17, GMP, Python/SymPy and Node):
```sh
old=research/math-fleet/workers/w39/runs/20261204T2006Z-oeis-a154404/search/generation97-odd-wheel
new=research/math-fleet/workers/w39/runs/20261204T2006Z-oeis-a154404/search/generation98-odd-wheel
work=$(mktemp -d)
for x in primary.cpp audit.cpp certify.py verify-compact.mjs; do
  git show e496c8dbd14b79c92ad0dfdf8344a967d26695ce:"$old/$x" > "$work/$x"
done
cp "$new"/{census.cpp,census-audit.cpp,coverage.py,compact.py,1947063273366939.json,1822348922064265.json} "$work/"
cd "$work"
g++ -O3 -march=native primary.cpp -o primary
g++ -O3 -march=native audit.cpp -o audit
./primary 120 > primary120.tsv 2>primary120.log
./audit 120 > audit120.tsv 2>audit120.log
cmp primary120.tsv audit120.tsv
awk '$2<=116' primary120.tsv > prefix116.tsv
awk '$2>116' primary120.tsv > tail120.tsv
g++ -O3 -march=native census.cpp -o census
g++ -O3 -march=native census-audit.cpp -lgmpxx -lgmp -o census-audit
./census tail120.tsv > census120.tsv
./census-audit tail120.tsv > audit120-census.tsv
cmp census120.tsv audit120-census.tsv
python coverage.py tail120.tsv census120.tsv > coverage.json
for n in 1947063273366939 1822348922064265; do
  python certify.py "$n" | python compact.py > "$n.reproduced.json"
  cmp "$n.json" "$n.reproduced.json"
  node verify-compact.mjs "$n.json"
done
sha256sum *.tsv coverage.json
```
All earlier code attribution and references are preserved by the immutable G97 parent. For the bounded strong-prime tests use the same verified 64-bit test bases as G97. Individual exact integer certificates avoid reliance on these bounds for the two minima.

The unique minimum late-sieve score (26) is attained by a target with 12 representations, while the unique minimum prime count (4) has 37 late survivors. Therefore neither the early nor late sieve minimizer should be assumed to minimize a(n). The full conjecture, not a surrogate sieve objective, is the target. No count below three was found. Next: use late-score prioritization for disjoint score >=121 classes or investigate a proof route that relates higher-sieve survival to genuine primes; do not repeat the <=120 region.
