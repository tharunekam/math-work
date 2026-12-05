# Four ordered Bose charts at q = 32 and 128

For q equal to 32 or 128, set m=q+2, W=m², and V=q²−1. The chart field is the binary polynomial quotient with modulus 0x409 for q=32 or 0x402b for q=128. The residue of X is a primitive element α in either field. The base set D consists of j modulo V with αʲ+α^(qj)=1. Each trial chooses two windows from D and two from 5D, using all six possible orders across consecutive trial IDs. It chooses four separately generated phases t. In window j the available sites are exactly the integers x in [jW,(j+1)W) satisfying x modulo V in u_j D+t_j. All physical lifts are available, including pairs of sites with the same label. Add one to every reported site to use the interval [1,4m²].

The program begins with dense one-chart selections and a mixed selection. It then removes and reinserts marks, using seeded restarts and exchanges. The incremental integer-difference bitset checks every proposed insertion. A separate full distance enumeration verifies the final witness before emission. A completed trial certifies a feasible ruler for that one arrangement. Neither the phase space nor the subsets of a single pool have been exhaustively searched.

## Run and independently verify

The program has no third-party dependencies. Positional arguments after the executable are q, 64-bit seed, first trial ID, trial count and local-search sweeps per trial. Defaults are 32, 650030, 0, 6 and 64. The output has one flushed JSON record per trial. Every record includes the polynomial, phases, ordered units, integer sites, count, candidate pool size and number of attempted insertions. A trial depends only on q, seed, trial ID and sweep budget, so it can be split among machines or rerun independently.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Werror search.cpp -o search
./search 32 650030 0 6 64 > q32.jsonl
python3 verify.py --q 32 --seed 650030 --first 0 --count 6 --sweeps 64 \
  --output q32-receipt.json q32.jsonl
```

The Python verifier reconstructs the trace-one set independently and checks its entire relative-difference property. It validates each phase and unit, the chart of each site and the size of each candidate pool. It then enumerates all unordered sums including diagonals. Distinctness certifies integer Sidon. It rejects duplicate trials, and the exact-domain arguments also reject missing or extra trials. Its receipt includes the best witness with window populations, a size histogram, trial coverage and operation counts. To inspect several outputs without requiring a single contiguous domain, run `python3 verify.py --output summary.json FILE1 FILE2 ...`.

## Finite hosted experiment

Use a seed of 650030 and 2048 sweeps per trial. For q=128, a shard covers 18,432 consecutive trial IDs starting at 18,432 times the zero-based shard number. For q=32, a shard covers 131,070 IDs starting at 131,070 times its shard number. Each shard covers all six ordered assignments equally. The shard limits specify a real finite search budget; elapsed time depends on the host.

At 60 trials per field the local single-process benchmark took 4.70 seconds for q=128 and 0.66 seconds for q=32, about 24 minutes per recommended shard at these rates. The 60-trial maxima were 145 and 46 marks, respectively. The verified 145-mark witness occupies four windows with 35, 8, 6 and 96 marks. The 46-mark witness uses 18, 5, 5 and 18. The receipts record full witnesses. These are lower bounds for this restricted arrangement; the known unrestricted Bose construction already supplies at least 2q marks in this target.
