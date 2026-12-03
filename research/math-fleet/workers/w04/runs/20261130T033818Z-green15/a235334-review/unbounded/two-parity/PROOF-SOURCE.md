# Odd and even A235334 families with unbounded cofactor ratios

Write `u = Dk`, `A = 2u²−1`, `Q = 2u²+1`. In each row assume that `A` is prime and every positive pair `a,b` with `ab=AQ` has square sum. Let `d` be a positive integer whose odd prime divisors are all 3 modulo 4. Let `e` be any positive odd integer. Put `k=(2de)²+1`.

| Parameter | Choice of `D` | Range | Conclusion |
| --- | --- | --- | --- |
| Even `u` | `D=2d²` | `e⁴<4D` | `Q` is prime |
| Odd `u` | `D=d²`, with `d` odd and `d≥3` | `e⁴<2D` | `Q` is prime |

In both rows `k` is odd. For every prime dividing `k`, the square of `2de` is `−1` modulo that prime, so its multiplicative group contains an element of order four. Thus every prime of `k` is 1 modulo 4. The two factors `D,k` are coprime, and `D` contains the full powers of two and of every prime 3 modulo 4 in `u`.

## The obstruction

Suppose that `Q` is composite. The general integer descent gives integers `v,j,z` and `s∈{1,−1}` with `v=sk+2Dj`. Its positive integer `g=2v²−k²` satisfies `4D²g<k²+16`. Expanding the identity for `v` gives

\[
 g-k^2=8D\,j(sk+Dj).
\]

Consequently `g≡k² (mod 8D)`. When `D,k` are both odd, `j(sk+Dj)≡j(1+j)≡0 (mod 2)`. This gives `g≡k² (mod 16D)` for odd parameters. [General descent and square bounds](../../../number/A235334-prime-smaller-factor-descent.md)

**Even parameters.** Here `k=2De²+1`. Since `D` is even and `e` is odd, `k²≡4D+1 (mod 8D)`. Thus positive `g` is at least `4D+1`. For `D=2` the hypotheses force `e=1` and `k²+16=41<128=16D³`. For `d≥2` we have `D≥8` and `e²≤D−1`, since `e⁴<4D≤(D−1)²`. Therefore

\[
 k^2+16=4D^2e^4+4De^2+17
 \le 4D^2(4D-1)+4D(D-1)+17 <16D^3.
\]

The upper bound on `g` gives `g<4D`, a contradiction.

**Odd parameters.** Here `k=4De²+1`. The oddness of `e` gives `k²≡8D+1 (mod 16D)`. Hence positive `g` is at least `8D+1`. Since `D≥9` and `e⁴<2D`, we have `e²≤D` and

\[
 k^2+16=16D^2e^4+8De^2+17
 \le 16D^2(2D-1)+8D^2+17 <32D^3.
\]

The upper bound now gives `g<8D`, again a contradiction. The modulus `8D` alone would give residue one in this case.

## Scope and actual examples

The integer `e` can have arbitrary prime support. For each odd `e`, choose `d` to be a sufficiently large power of three in either row. The size conditions then hold and `k/D` equals `2e²+1/D` in the even row or `4e²+1/D` in the odd row. This proves that the ratios of the full split-prime cofactor to the remaining part of `u` are unbounded within each parameter set. The implication makes no assertion about the frequency of parameters satisfying its two premises.

| Parity | `d` | `e` | `D` | `k` | `u` | `⌊k/D⌋` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Even | 147 | 7 | 43,218 | 4,235,365 | 183,044,004,570 | 98 |
| Odd | 501 | 17 | 251,001 | 290,157,157 | 72,829,736,564,157 | 1,156 |

Both `A` and `Q` are prime in both rows. The positive divisor pairs of `AQ` are `(1,AQ)` and `(A,Q)`, up to ordering, and their sums are `(2u²)²` and `(2u)²`, respectively. The Python standard-library checker verifies the four primes by recursive Pocklington certificates, verifies the parameters and checks both square identities. Run `python3 check_examples.py` in this directory. [Certified integers](examples.json) · [Checker](check_examples.py)

These two conclusions are ordinary proofs on the displayed domains of registered H2. The full registered H2 has broader scope. The independently kernel-checked wide descent supplies the underlying `descend` identity, and the proposed one-parameter Lean file uses the unrefined general bound on a separate polynomial family. [One-parameter theorem](../PROOF.md)
