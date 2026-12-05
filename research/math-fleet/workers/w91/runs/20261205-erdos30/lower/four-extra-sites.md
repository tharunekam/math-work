# Four additional sites for every prime power from five onwards

Let h(N) denote the maximum size of a Sidon subset of {1,…,N}, with uniqueness of unordered pair sums including double summands. For every prime power q ≥ 5 there is a q-mark Sidon set in {1,…,(q−1)²−4}. In the quadratic Bose construction one can choose a primitive generator and cut out at least 2q+2 consecutive empty sites from the cyclic ruler of period q²−1. The complementary interval has precisely the stated length. For q=4 the claimed interval contains only five sites; four marks would require six distinct positive differences, while at most four are available.

The proof of the uniform statement combines an ordinary geometric argument with finite, reproducible arithmetic certificates. The full geometric argument and exhaustive finite coverage have not been formalized in Lean. The separate Lean records say exactly which components the kernel has checked.

## Infinite tail and finite reduction

The quartic argument in `bose-primitive-quartic.md` constructs the arc whenever a primitive element with trace t and norm n satisfies
`n t² − n² − n − t = 0` and `t³ − 5nt + n + n² ≠ 0`. A degree-d Lang cover counts dth powers on the normalization of the quartic, with error at most 11√q+6 uniform in d and in the characteristic. The primitive-element sieve and primorial bounds in `bose-quartic-effective-sieve.md` then give the required point whenever q ≥ 53,699,584. The exact integer program `verify_quartic_effective_cutoff.js` also applies the sharper individual sieve to each smaller prime power.

Among 3,210,380 prime powers between 5 and that cutoff, the sharper individual bound leaves exactly 49,365 primes and 238 proper prime powers. The remaining primes are recorded line by line in `quartic-residual-primes.txt` (SHA-256 e8fad4b07035c0ac5e150a69c4496d19548a2cd9f473c6351785c5b5faf54c48). The remaining proper powers are recorded separately in `quartic-residual-extensions.json`.

## Exact finite witnesses

For an odd prime p, `prime_quartic_witnesses.py` searches t in the prime field and solves a quadratic for n. It checks irreducibility of X²−tX+n and checks primitivity using every distinct prime factor of p²−1. The independent checker uses the companion matrix, validates its full-period and prime-divisor order tests, and rechecks both quartic conditions. For direct-gap witnesses it enumerates the trace through its second-order recurrence and measures the actual circular gaps. Each of the eight jobs in Actions run 47485790084 processed a disjoint residue class of indices in the single hashed list. The same run records every witness. [Prime witness jobs](https://github.com/tharunekam/math-work/actions/runs/47485790084)

For proper powers, `generate_quartic_extensions.js` constructs the two finite-field layers and `verify_quartic_extensions.py` checks the supplied certificate by independent polynomial-basis arithmetic. Of 238 cases, 236 admit a primitive witness on the quartic off the exceptional curve. For q=8 and 9 the direct certificates give at least 18 and 20 empty sites respectively. Each of the finite witnesses thus supplies the same interval conclusion as the infinite-tail argument.

This proves a lower bound at an explicit family of inputs. It does not establish the two-sided asymptotic estimate for all N in Erdős Problem 30.
