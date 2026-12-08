# Two sharp direct-return prime bounds

Let $q$ be a prime satisfying $q\equiv1\pmod{3\cdot2^{k+2}}$ and $53^2\mid q+1$. The least such prime is **210,817,253,377** at $k=18$ and **3,453,757,685,761** at $k=24$. Both occur as divisors of the indicated powers of 53. When 53 is the unique repeated odd prime of a unitary-perfect number, the ordinary-prime successors rule out both endpoints. The least arithmetic odd-seed primes left after those exclusions are 308,017,102,849 and 49,261,395,836,929. [Exact seed multipliers](odd-multiplier/README.md) · [Unitary exclusions and the new bounds](endpoint-exclusions/README.md)

| Level | First positive CRT solution | Step | Smaller composite terms | First prime |
|---:|---:|---:|---:|---:|
| 18 | 7,581,204,481 | 8,836,349,952 | 23 | 210,817,253,377 |
| 24 | 60,599,304,193 | 565,526,396,928 | 6 | 3,453,757,685,761 |

The two congruences give one arithmetic progression at each level. For each of the 29 terms preceding an endpoint, the kernel checks an explicit divisor strictly between one and the term. The proof applies to every natural number satisfying the two congruences. [Universal bounds and endpoint congruences](../../../../lemmas/DirectReturnBounds.lean)

## Why the endpoints are prime

| Candidate $N$ | Residue $x$ | Power $K$ | $x^{K/2}\bmod N$ | $x^K\bmod N$ |
|---:|---:|---:|---:|---:|
| 210,817,253,377 | 32,013,175,138 | $2^{20}$ | $N-1$ | 1 |
| 3,453,757,685,761 | 417,990,962,454 | $2^{26}$ | $N-1$ | 1 |

Repeated squaring verifies the two residues in each row. For any divisor $d>2$ of $N$, these identities descend modulo $d$. The half power is congruent to $-1$, which differs from 1 modulo $d$. The multiplicative order is therefore exactly $K$. The residues $1,x,\ldots,x^{K-1}$ are distinct, so $d\ge K$ by the pigeonhole principle. Each candidate is odd and has $\sqrt N<K$. A factorization into two factors greater than one would have a factor at most $\sqrt N$, giving a contradiction.

The argument applies to every divisor $d>2$, including composite divisors. `EndpointDyadicPrimes.lean` proves both primality statements and combines them with the lower bounds to prove both least-prime statements. The core definition of primality is $2\le N$ together with the assertion that every divisor of $N$ equals 1 or $N$, precisely the right-hand side of Mathlib's `Nat.prime_def`.

## Reproduction

From the root of the research checkout, supply the bin directory of the pinned Lean 4.33.1 release.

~~~sh
python3 verification/erdos1052/direct-return-bounds/session-2237/replay-dyadic.py \
  --bin /path/to/lean-4.33.1-linux/bin \
  --bounds lemmas/DirectReturnBounds.lean \
  --receipt /tmp/direct-return-dyadic.json
~~~

The driver rebuilds all six source modules in an empty directory, treats warnings as errors, audits five exported declarations and runs `leanchecker --fresh` separately on every module. The finite sieve independently reproduces both endpoint values. [Arithmetic sieve](../sieve.py)
