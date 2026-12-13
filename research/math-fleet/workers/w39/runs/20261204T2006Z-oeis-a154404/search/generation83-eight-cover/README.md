# Generation 83: eight distinct primes in the next consecutive interval

The full A154404 conjecture remains open. This is a finite threshold census, preserving the original index ranges 2 <= s <= n+1 and 1 <= t <= n, and deduplicating shifts only for the distinct-prime lower bound. It continues immediately after generation 82. Both independent programs cover every n in [50020456669185, 50020498612224]. Each has >= 8 distinct prime summands. The exact indexed count is >= the distinct count.

The two variants adapt generation 82's independently laid-out counters (see source headers). The odd-only binary bit planes saturate at eight and the full-target unary masks store at-least-k. Sorted shifts beyond H are tested only for targets with a shortfall. The new bounded strong-prime tests use the proven finite thresholds from [Jiang and Deng, Math. Comp. 83 (2014), 2915–2924](https://doi.org/10.1090/S0025-5718-2014-02830-5) and [Sorenson and Webster, Math. Comp. 86 (2017), 985–1003](https://doi.org/10.1090/mcom/3134). The code enforces the stricter bound. This is not a probabilistic assertion. Sieve windows use p^2 as the first possible composite and all primes through sqrt(hi). Shift enumeration stops above hi-3. The two algorithms use independent Catalan recurrences, primality powering orders and sieve layouts. The exact trial-division audit independently classifies all eligible pairs for all five <=1 prefix-prime targets; see audit.log. Its final summary was present before the grouped wrapper timed out, so no separate successful exit status is claimed for audit.py.

Replay using g++ -O3 -march=native -std=c++17 -Wall -Wextra (assertions enabled), build binary.cpp as binary and unary.cpp as unary, then:

```sh
bash run_shard.sh 0 50020456669185 8388608 268435456
bash run_shard.sh 1 50020465057793 8388608 268435456
bash run_shard.sh 2 50020473446401 8388608 268435456
bash run_shard.sh 3 50020481835009 8388608 268435456
bash run_shard.sh 4 50020490223617 8388608 268435456
python3 audit.py shard-{0,1,2,3,4}.binary > audit.log
```

All five completed shell receipts record both zero exit statuses (the wrapper requires equality) and a successful cmp. The output streams are reconstructible using the above commands; hashes are in RECEIPT.json. No incomplete pilot is credited. No claim of exact counts everywhere, Lean verification, a counterexample, or a universal proof.
