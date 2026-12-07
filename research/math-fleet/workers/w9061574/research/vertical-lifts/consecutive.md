# Four initial layers and three arbitrary consecutive layers

Let $D=122558759327=127\cdot139\cdot163\cdot191\cdot223$. For every $L\ge0$ there is an infinite arithmetic progression of positive roots $n$ coprime to 6 for which $1+n^D2^k3^\ell$ is composite for all nonnegative $k,\ell$ in the union of

- the three whole layers $\ell=L,L+1,L+2$,
- the five diagonals $k-\ell\in\{-2,-1,0,1,2\}$ and the strip $k-\ell\equiv3\bmod4$,
- the five grids where one of $127,139,163,191,223$ divides both exponents.

There is also a single progression covering the four whole initial layers $\ell=0,1,2,3$ along with every diagonal, strip and grid above.

## The third positive layer

The old minus template in **adjacent-receipt.json** gives $y^7$ with complete layers 49 and 50, five diagonals and the strip. Write its root modulus as $6H$. The 289 classes in **consecutive-third.json** cover all 24,418,800 residue classes of $k$ at $\ell=51$. Eleven classes use carried divisors and 278 classes use fresh divisors. The fresh classes may have periods divisible by 7. The verifier checks the period of every divisor and the entire finite union on its full period.

For prescribed $L$, let $t=49-L$. On the prime-to-6 modulus $H$ take $m=6^t y^7\bmod H$. Translate every class $(a,e)$ on the new layer to $k=a-t\bmod e$. For its fresh divisor $d$, prescribe $m=-[2^{a-t}3^{L+2}]^{-1}\bmod d$. The previously fixed divisors satisfy their translated congruences by direct replay. Simultaneously shifting both coordinates preserves the five differences and the strip. Negative shifts are valid because both 2 and 3 are units modulo every original divisor; one can increase a shift by a common period to obtain nonnegative exponents.

For every fresh divisor $d$, the verifier checks $2^e=1\bmod d$ and $3^u=1\bmod d$, where $u$ is obtained by removing all five grid primes from $d-1$. The integer $2eu$ is coprime to $D$ and annihilates the prescribed local multiplier. For the older blocks the same per-block exponent identities as in the preceding arbitrary-pair certificate give $6^u=y^{7u}=1\bmod d$. No prime assumption on the CRT blocks enters the argument.

## The extra initial layer

For $L=1$, take $t=48$ and retain the three protected positive layers. The 152 classes in **consecutive-initial.json** cover all 1,092,960 residues of $k+48$. Seven classes use divisors already available, including the factor 3 on even $k$ when $m=5\bmod6$. For each of the 145 fresh classes the local multiplier is $-2^{-(a-48)}\bmod d$; its verified exponent $2e$ is coprime to $D$. At positive $\ell$ the expression is 1 modulo 3, so this last attachment is specific to $\ell=0$.

In all cases invert $D$ modulo the stated local exponent and apply the Chinese remainder theorem to the resulting roots. The verifier directly checks $n^D=m$ modulo the complete modulus. Every fixed divisor is smaller than the displayed root, and the same holds further along its positive arithmetic progression. If a grid prime $q$ divides both exponents, odd-power factorization gives the additional proper divisor of $1+(n^{D/q}2^{k/q}3^{\ell/q})^q$.

## Replay

```sh
node adjacent.mjs | diff -u adjacent-receipt.json -
node consecutive.mjs | diff -u consecutive-receipt.json -
node consecutive.mjs 350
```

The default receipt records a 20,870-digit root and a 20,871-digit modulus for the four initial layers, using 898 pairwise coprime blocks including 6. The optional argument constructs three consecutive layers at the specified location, using 753 blocks. Both checks preserve the original diagonal and strip progression. The entire Erdős 203 assertion remains open.
