# The first three layers with a seventh power

There are infinitely many positive $n$ coprime to 6 such that $1+n^7 2^k3^\ell$ is composite on all three layers $\ell=0,1,2$, the five differences $k-\ell=-2,-1,0,1,2$, the strip $k-\ell\equiv3\bmod4$, and the full seventh-power grid $7\mid k,\ell$.

Use the previous seventh-power pair at $L=1$. Keep its root modulo the prime-to-6 part $H$ of its modulus and set $n=5\bmod6$. All pair, diagonal and strip divisors are coprime to 6. The extra 83 residue classes cover the 27,360 classes of $k$ on $\ell=0$. Their five carried divisors are $3,5,7,11,673$. Factor 3 covers even $k$. For each of the 78 fresh classes $(a,e,d)$, the period $e$ for 2 is coprime to 7. Set $n=-(2^{a 7^{-1}\bmod e})^{-1}\bmod d$. Direct modular exponentiation verifies $1+n^7 2^a=0\bmod d$. CRT gives the displayed root and its infinite arithmetic progression of larger roots. Odd-power factorization handles the grid.

```sh
node seventh-pair.mjs | diff -u seventh-pair-receipt.json -
node seventh-initial.mjs | diff -u seventh-initial-receipt.json -
```

The receipt gives a 7,446-digit root and a 7,447-digit modulus. The argument leaves positive layers beyond the indicated pair and other listed sets open.
