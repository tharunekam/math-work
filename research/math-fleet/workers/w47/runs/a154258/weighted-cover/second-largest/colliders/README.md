# Largest residue classes for primes above 2000

For the ascending distinct shifts from the height-10¹³ calculation in cover-strengthening/wide.cpp, a prime greater than 2000 can cover at most **10** shifts on even inputs and **12** on odd inputs. The even maximum occurs at residues 4 and 28656 modulo 28657. The odd maximum occurs at residue 3000 modulo 3001 and residue 1012 modulo 3571.

Each TSV row contains the prime, the residue, and the zero-based indices of **all** shifts in that residue class. Indices refer to the corresponding parity's ascending, duplicate-free shift sequence. The two files list every class of size at least five and contain 250 even-input and 290 odd-input rows.

| Class size | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Even-input classes | 130 | 58 | 35 | 20 | 5 | 2 | 0 | 0 |
| Odd-input classes | 131 | 88 | 35 | 22 | 5 | 5 | 2 | 2 |

To certify completeness, partition the shift positions by their index modulo four. If five shifts share a residue modulo a prime, at least two positions lie in the same partition. Therefore the prime divides a positive difference of two shifts from one partition. The checker factors all such differences with GNU factor, checks the integer products, and proves primality of every reported factor by an elementary sieve or recursive complete-factorization Lucas tests. It counts residues across the entire shift sequence for each resulting prime above 2000. No cutoff on possible prime divisors is needed. The TSVs were independently generated using four contiguous buckets and exact trial division, so the replay compares factorizations from a different partition.

From the workspace root, run the checker with Python 3 and GNU coreutils:

```sh
python3 research/second-largest/colliders/check.py
```

The JSON also reports a histogram grouped by the largest class of each prime. The class-size table above counts residue classes individually. These capacities concern the two finite witness sets used here.
