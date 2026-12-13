# Generation 84: sparse full census on the next consecutive interval

Parent: 4eaa9b8bd64192ccd4ca3e3b2e0200000b80c899. Exact registered statement blob: 0272067ceb5dbe22f40398c65439db9d639994f3. This is finite evidence, not a proof of the original conjecture.

Each program constructs all eligible Fibonacci-Catalan shifts (indices s>=2,t>=1), deduplicating shifts but retaining indexed multiplicity. For each target, the shifted exact prime sieve marks the union of prime residuals for the 596 shifts <= 2^26. Every unmarked target is then fully classified over the complete shift inventory, not stopped at a threshold. Since every eligible odd prime residual is either covered by the prefix or checked in the exhaustive fallback, positivity on the interval follows if no zero survives. The second implementation separately generates Catalan numbers and base primes, uses full-target rather than odd-parity bitmaps, and uses twelve rather than seven prime bases for the fallback. Both share the mathematical shift reduction and deterministic bounded strong pseudoprime theory. See source comments and g83 references.

Replay in this directory with:
```sh
g++ -O3 -march=native -std=c++17 -Wall -Wextra primary.cpp -o primary
g++ -O3 -march=native -std=c++17 -Wall -Wextra independent.cpp -o independent
bash run.sh 0 50020498612225 33554432 67108864
for i in $(seq 1 16); do bash run.sh "$i" "$((50020532166657+(i-1)*268435456))" 268435456 67108864; done
python3 audit.py > audit.json
sha256sum candidate-counts.csv audit.json
```

Use bounded groups of at most two shards if the execution wrapper has a short timeout. Shard receipt requires both successful exits and byte comparison. No credit for partial runs.

All 17 complete pairs matched. 4,328,521,728 new consecutive targets, zero counterexamples, 198 zero-prefix candidates, 4,555 exact prime witnesses across the latter. The minimum among those 198 candidates is twelve, attained twice, with all 3,430 eligible indexed pairs independently classified by trial division in audit.py. It is NOT the exact minimum across the whole interval. Next untested consecutive target: 50024827133953. Sources and candidate counts are bound by Git blob IDs and SHA-256 in RECEIPT.json. Raw output is reproducible from the manifest; no upstream submission.
