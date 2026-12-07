# An explicit obstruction for the stage-16 multiplier progressions

The positive exponent pair $(k,\ell)=(9,1)$ avoids all **166,289** assigned primes in both versions of the construction. Its coefficient is $F=2^9 3=1536$. The linear multiplier progression contains arbitrarily large $m$ for which $1536m+1$ is prime. The polynomial for the centered power progression is irreducible over the rationals and has no fixed prime divisor. These conclusions concern the two specified progressions; other choices of multipliers or stronger restrictions on them remain available for Erdős 203.

## Exact inputs and replay

The period-2520 construction has 148,593 exterior primes. The ordinary prefix consists of 7,735 authenticated rows, 134 cross-cell rows and the rows of the first 16 stages on the third mod-11 branch. This gives 17,696 ordinary primes, all distinct from the exterior roster. The first 16 stages are pinned to worker commit `90a78c57822a63de449732903021b23cd8383dde`. The verifier checks their concatenated SHA256, the 7,735-row prefix SHA256, and the sorted full centered-root table SHA256.

```sh
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_full_progression_obstruction.mjs /tmp/w74-7735.json
```

For every assigned prime $p$, the verifier reconstructs the original multiplier residue $m_p$, the centered multiplier residue $m'_p$ and an $E$th root of $m'_p$. It evaluates the two integers $1536m_p+1$ and $1536m'_p+1$ modulo $p$ using BigInt. All residues are strictly between 0 and $p$. The sorted lists of $(p,\text{remainder})$ have SHA256 `51c7ab070724a28ee818c31973f8f12e01a0be4364fa5b93d52a4e59907f04b6` and `5a2b5edb5cd0b82d67152b3050650d0d36cc55d445f784dcee8c9e3242a0a315`, respectively. The same direct checks hold for $(5,7),(5,9),(1,17),(11,9),(13,7),(2,19),(5,17),(13,9),(17,5)$ with both remainder tables for each pair in the JSON receipt. Their two coordinates are positive and coprime, so the common-divisor perfect-power grids do not contain any of them. The $(9,1)$ pair also misses the exceptional quartic grid for every $D$.

## The unrestricted CRT multiplier

Let $P$ be the set of assigned primes, $A=6\prod_{p\in P}p$, and $m=a+At$ the ordinary CRT class. The initial 1,431-prime construction used exactly $6$ times its ordinary prime product, and the later additions supply further pairwise-distinct prime moduli. At every $p\in P$, the local check gives $p\nmid 1+1536a$. Because $6\mid1536$, the same coprimality holds at 2 and 3. Finally $\gcd(1+1536a,1536)=1$. Thus
\[
 \gcd(1+1536a,1536A)=1.
\]
Dirichlet's theorem applied to $(1+1536a)+1536At$ gives infinitely many prime values and arbitrarily large $t\ge0$. Each resulting $m$ still meets all the previously imposed ordinary CRT conditions and is coprime to 6. The companion Lean theorem translates this prime-by-prime hypothesis on an arbitrary finite roster into arbitrarily large prime-producing parameters. The finite instantiation is supplied by the executable verifier above.

Reference: [Mathlib's Dirichlet theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html).

## The centered E-th-power multiplier

Write $m=(x_0+At)^E$ for the centered construction. The certified local nondivisibility again applies to each $p\mid A$, independently of $t$. For a prime $p\nmid A$, choose $t\equiv -x_0 A^{-1}\pmod p$; the test value $1+1536(x_0+At)^E$ then equals 1 modulo $p$. Hence it has no fixed prime divisor. More strongly, for any prescribed finite set of further primes outside $A$, perform these congruences simultaneously by CRT. This supplies arbitrarily large $t$ for which *all* the previously assigned and all the additional primes fail to divide the number at $(9,1)$. Thus no finite set of primes can give a uniform cover on this full, unchanged centered progression.

For every $E\ge1$, the monic polynomial $X^E+1536$ is Eisenstein at 3 because $3\mid1536$ and $9\nmid1536$. Its reciprocal $1+1536X^E$ is irreducible over $\mathbb Q$; reversal preserves a nontrivial factorization in either direction for polynomials with nonzero constant and leading terms. Linear substitution $X\mapsto x_0+At$ with $A\ne0$ is an automorphism of $\mathbb Q[X]$, so the centered test polynomial is also irreducible. The argument concerning its fixed divisors holds for every positive degree, including the actual 828-digit degree $E$. No assertion about infinitely many prime values of this high-degree polynomial is required.

## Registered targets

The two open first-level assumptions both require a global cover. R1.H1 requires every exponent pair to lie in one axis-aligned residue rectangle for a distinct prime. R2.H1 covers all $k\ge1$ and $\ell\ge0$ with such rectangles, the common-odd-divisor grids, or the stated quartic grid. The second hypotheses in both reductions have accepted proofs. The positive hierarchy on one restricted sublattice establishes smaller worker results; the explicit uncovered pair rules out turning the existing finite phase assignments into either complete coverage certificate for these progressions.

[Original problem](https://lefttosolve.com/p/Erdos203.erdos_203) · [R1.H1](https://lefttosolve.com/p/Erdos203.erdos_203.R1.H1) · [R2.H1](https://lefttosolve.com/p/Erdos203.erdos_203.R2.H1).
