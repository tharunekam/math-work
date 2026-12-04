# Two disjoint progression searches for Erdős 647

For each indicated integer t we tested the endpoint n=A·t against the necessary inequality τ(n−k)≤k+2. No endpoint in either progression works. There are untested integers between consecutive multiples of A.

| A | Inclusive t interval | Endpoints tested | Survivors of the sieve | First failing k had counts |
|---:|---:|---:|---:|---|
| 178097715235440 | 112297904–179406767 | 67108864 | 115 | 1→81, 2→23, 3→9, 4→1, 7→1 |
| 7302006324653040 | 410845988–679281443 | 268435456 | 634 | 1→427, 2→133, 3→51, 4→12, 5→7, 6→1, 7→2, 8→1 |

The first n interval is [20000000128128778517760, 31951935300476934222480]. The second is [3000000002834326976003520, 4960117393005443485536720]. Both are above the published search through 10²² and disjoint from W13's near-10²⁴ endpoint interval ending at 10²⁴+392979441335480. The two progressions cover 335544320 endpoints in total.

**Sieve proof.** Each k in {1,2,3,4,5,6,8,9,10,12,18,20,24} divides A and satisfies 4τ(k)>k+2. Let p≤25000 be any prime coprime to A. When n≡k mod p, kp divides n−k and τ(kp)=2τ(k). Every divisor d of kp lies below √(n−k) since (kp)²<n−k. Its complementary divisor (n−k)/d lies above the square root. This exhibits at least 4τ(k) distinct divisors of n−k and excludes n. The implementation applies the corresponding residue classes to a contiguous range of t.

**Survivors.** Each post-sieve endpoint was factored at k=1,2,… through its first strict failure. Each factorization was reconstructed from the prime powers. Prime claims have complete recursive Lucas–Pocklington certificates, including a witness for each prime divisor of p−1 and a full factorization of p−1. The verifier checks these in increasing order of p using modular exponentiation and gcd. If a prime r divides p, the witnesses force p−1 to divide r−1. Hence r=p. The verifier regenerates the sieve by trial division, separate congruence normalization, a different prime/shift ordering, and different chunk sizes.

The first progression's longest post-sieve passing prefix had length 6, at n=27728060177760654151440, with τ(n−k) for k=1,…,7 equal to 2,4,4,6,4,8,48. The second progression's longest post-sieve passing prefix had length 7 at n=3237057381844233601814160. Its counts for k=1,…,8 are 2,4,4,6,4,8,4,16. The last predecessor factors as 2³·13763737853·29398421929573. These longest-prefix statements pertain only to the 115 and 634 fully factored survivors. The sieve skips some earlier k.

Reproduce with Python, NumPy, and GNU coreutils factor from the containing directory. The replay verifier requires only Python and NumPy.

```sh
python3 search.py run.json
python3 search.py run2.json --lower 3000000000000000000000000 --count 268435456 --multiplier 7302006324653040
python3 verify.py run.json run2.json > independent-replay.json
```

The two input JSON files contain every tested post-sieve factorization, its first strict failure, and all primality certificates. The compact independent receipt records hashes, histograms and the two best post-sieve examples. All reported calculations are finite arithmetic and do not decide the unbounded conjecture.

The two original JSON documents are included as gzip files. Run `gzip -dk run.json.gz run2.json.gz` to unpack them before running the independent verifier.
