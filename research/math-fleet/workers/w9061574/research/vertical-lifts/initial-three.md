# Three initial layers and arbitrary adjacent layers

Let $D=122558759327=127\cdot139\cdot163\cdot191\cdot223$. Infinitely many positive integers $n$ coprime to 6 make $1+n^D2^k3^l$ composite simultaneously on the following subsets of the nonnegative exponent plane.

- All three whole layers $l=0,1,2$.
- The five diagonals $k-l\in\{-2,-1,0,1,2\}$ and the strip $k-l\equiv3\pmod4$.
- Every grid on which both $k$ and $l$ are divisible by one of $127,139,163,191,223$.

For each prescribed $L\ge0$ there are also infinitely many $n$ satisfying the same diagonal, strip and grid conclusions and both complete layers $l=L,L+1$. The initial triple uses 3 as a divisor at $l=0$. At positive $l$ the expression is 1 modulo 3.

## Construction

Take the verified minus template in **adjacent-receipt.json** and write its root as $y$ and its modulus as $6H$. Its two layers are 49 and 50. For the prescribed pair impose $m=6^{49-L}y^7\bmod H$, with negative powers interpreted in the unit group. The translation $(k,l)\mapsto(k+49-L,l+49-L)$ preserves differences. Each original divisor is coprime to 6, so an arbitrary integer shift can be replaced by a nonnegative shift with the same powers of 2 and 3 modulo that divisor. The script verifies the translated congruences on all 347 rows of the two original covers. The previous adjacent verifier establishes that these exponent classes exhaust the nonnegative integers.

For the initial triple use $L=1$. The 36 rows of **initial-three-classes.json** cover all 1,632 residues of $j=k+48$. Three carried divisors are 5, 17 and 13. The fourth uses 3 on even $j$ and requires $m=5\bmod6$. For each of the 32 fresh classes $(a,e,d)$ impose $m=-2^{-(a-48)}\bmod d$. The Chinese remainder theorem and the checked equalities $2^e=1\bmod d$ certify this layer. For the arbitrary adjacent pair set $m=1\bmod6$ and omit the initial attachment.

Decompose the full modulus into the explicit pairwise coprime blocks from the previous certificates, the fresh blocks if present, and 6. For each odd block $d$ set $u$ equal to $d-1$ with all factors from the five grid primes removed. On every original block, direct modular exponentiation verifies $6^u=y^{7u}=1\bmod d$, uniformly in $L$. Every fresh block directly satisfies $m^u=1\bmod d$. The inverse of $D$ modulo $u$ produces the local root $m^{D^{-1}\bmod u}$. CRT combines these local choices with $n=m\bmod6$. The verifier independently confirms $n^D=m$ modulo the full modulus. The exponent identities apply to each block without a primality assumption. All roots in the positive arithmetic progression above the listed divisors work. If a named grid prime $q$ divides $k,l$, the term equals $1+x^q$ with $x>1$. The odd-power factorization gives a proper divisor.

## Replay

```sh
node adjacent.mjs | diff -u adjacent-receipt.json -
node initial-three.mjs | diff -u initial-three-receipt.json -
node initial-three.mjs 349
```

The default receipt contains the 6,535-digit root and modulus and checks 507 CRT blocks including 6. The optional argument constructs a prescribed adjacent pair, including when the translation exponent is negative. Neither construction exhausts the exponent plane.
