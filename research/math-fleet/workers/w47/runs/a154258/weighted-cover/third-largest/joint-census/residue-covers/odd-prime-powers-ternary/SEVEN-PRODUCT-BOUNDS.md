# Surviving index pairs for mixed powers of seven and three

For each permissible odd prime, choose one residue of the Fibonacci sum to exclude. Write its true pair period as $T$ and its normalized period as $d=T/\gcd(T,6)$. The regular primes whose normalized period divides $2\cdot3^j$ for some $j$ are allowed in every row. For each additional prime allow $d\mid 2\cdot7^m3^j$, with $1\le m\le A$ and $0\le j\le B$. The following percentages are simultaneous lower bounds for the fraction of index pairs surviving on the four admissible phase pairs for each input parity. An infinity symbol allows every finite exponent. The percentages are rounded down. A dash means this calculation gives no positive lower bound.

| Maximum seven exponent A | Maximum three exponent B | Even input | Odd input |
|---:|---:|---:|---:|
| ∞ | 5 | 0.540846% | 3.529376% |
| 4 | 10 | 0.564446% | 3.552976% |
| 5 | 6 | 1.609748% | 4.598278% |
| ∞ | 6 | — | 0.245231% |
| 4 | ∞ | — | 1.612655% |
| 3 | ∞ | 7.079081% | 10.067611% |
| 5 | 8 | — | 0.957814% |
| 6 | 7 | — | 0.278751% |
| 7 | 6 | — | 1.361389% |

These are statements about residue covers, independent of how each prime's residue was selected. The underlying counting measure and the certified low-period core are those of `check-7-cubic.mjs`. For $T=2a7^m3^k$ with $a\in\{1,2\}$, the power of three in the normalized period is $\max(0,k-1)$. This accounts for the one-level shift in the finite summation.

## Arithmetic certificates

Set $h=T/2$. Any prime of exact period $T$ in the remaining primitive cofactor lies in one of the progressions $hi-1$ and $2hi+1$, as in the split and nonsplit cases of the underlying Fibonacci matrix. For each of 29 cofactors we multiplied every term through $L=2^{22}h$ on both progressions. The two counts are 4,194,304 and 2,097,151 per cofactor, giving 182,452,195 terms. The full residues are in `seven-progression-products-22.json` and `seven-additional-products.json`. Five new prime divisors occur, three at period 33,614, one at 100,842, and one at 259,308. Trial division and modular fast doubling prove their primality and exact pair periods. Removing all their powers leaves remainders coprime to both progression products.

Let $R$ denote a remaining cofactor. Every prime divisor exceeds $L$, so its number of prime factors counted with multiplicity is at most $N=\lfloor\log_{L+1}R\rfloor$. For $R>1$ at least one factor is at least the integer $N$-th root of $R$. Charge the other possible factors at $L$. The certified per-prime bound decreases with the prime, so this gives a rational upper bound on excluded mass. The checker rounds each resulting upper bound upwards in units of $2^{-80}$, retaining any stronger prior bound or verified finite residue histogram. In rows with unbounded $A$, the earlier analytic outer tail covers every $m\ge15$. In rows with unbounded $B$ the geometric remainder is charged individually for each included seven exponent. The full exact numerators and denominator are in `seven-product-bounds.json`.

```sh
node check-period-divisor.mjs
node check-seven-prime-orders.mjs
node --max-old-space-size=512 check-seven-progression-bounds.mjs
```

`ProgressionCutoff.mjs` uses integer arithmetic to recompute each modular product. `progression-cutoff.c` independently implements balanced products with GMP. `progression-flint.c` evaluates consecutive block products as polynomial values with FLINT. The mathematical identity speeding up the primitive-cofactor calculation is proved in `PAIR-PERIOD-GCD.md`.
