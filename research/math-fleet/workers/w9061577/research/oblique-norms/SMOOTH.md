# Searching large quotients through small prime factors

For every primitive $(b,d)$, use prime-root progressions to remove all powers of primes $p\le P$ from $|H(b,d)|$. Write $|H|=S R$ with $S$ the resulting smooth part and $\gcd(S,R)=1$. Enumerate both $e_0$ and $e_0R$ for every positive divisor $e_0\mid S$, including both signs and all previously specified numerator residues. This is complete when either the absolute quotient $|e|$ or its complement $|j|=|H/e|$ is $P$-smooth. A composite residual $R$ is consistently handled as a single factor. The method never requires an assertion that $R$ is prime. In particular if the upper bound on $|e|$ is at most $P$, the new mode covers exactly the earlier bounded-quotient window.

Compile `oblique.cpp` as in README.md. The native argument order is:

```sh
oblique --smooth n dLo dHi centerNumer centerDen bRadius primeBound minAbsJ maxAbsJ minAbsE maxAbsE
```

Independent direct BigInt controls are available via `node research/oblique-norms/smooth-audit.mjs`. Two rectangular neighborhoods recover the known large triples at 13527 and 7872. Their actual signed quotients are $-12028742132$ and $-1847560864$. The first quotient is 167-smooth and the second is 3023-smooth. Their native commands are

```sh
oblique --smooth 13527 33085 33089 5311247 33087 4 167 1000000000 1000000000000 1000000000 10000000000000
oblique --smooth 7872 49629 49633 -32351 49631 4 3023 1000000000 1000000000000 100000000 100000000000
```

The corresponding exact independent counters (coprime norms, signed admissible heights, odd third coordinates) are $(32,24,21)$ and $(245,390,367)$. The initial controls deliberately use neighborhoods containing known positive examples. For a cross-check of the ordinary and smooth implementations on the full same bounded box, `oblique --smooth 3 1 16 0 1 80 64 1000 9007199254740991 1 64` must reproduce $(10319,18270,12234)$ and the original triple $(690,378,-727)$.
