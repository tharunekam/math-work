# Positive periodic orbits for the fractional 3n+1 conjecture

Brier, Géraud-Stewart and Naccache prove the claimed behavior for every real seed in $[0,100]$. They offer US $61.6136875 or €40.7730749 and a plaque for the first complete proof or refutation, with publication in a refereed mathematical conference or journal. A positive periodic orbit lying entirely above 100 would refute both proposed alternatives. Its iterates would stay away from zero, and each integer part would exceed 18, the largest entry in the proposed 29-term cycle. [Original paper](https://arxiv.org/abs/2006.11634)

A Left to Solve contributor reports enumerating all primitive binary branch words up to cyclic rotation through period 32. They found only zero and the known 29-cycle. The proposed search below can detect longer periods by enumerating denominators. [Problem board](https://lefttosolve.com/p/arxiv-2006.11634)

## Deriving a necessary finite map

Write $h=0$ when the fractional part of the seed is below one half and $h=1$ otherwise. The step is $(3^h x+h)/2$. For a length-$k$ word containing $m$ upper steps, its affine composition is $(3^m x+C)/2^k$, with $C$ a nonnegative integer. Thus a periodic seed has rational value $C/(2^k-3^m)$. When $m=0$ the only periodic seed is zero. For a positive seed and $m>0$, both $C$ and $2^k-3^m$ are strictly positive.

The reduced denominator $q$ divides $2^k-3^m$ and is coprime to 6. This applies at every cyclic rotation. If $x=N/q$ is an actual periodic state in lowest terms, the next numerator before halving is $3^h N+hq$. Its greatest common divisor with $q$ is 1. It must be even because the next periodic state's reduced denominator is odd. The numerator after halving stays coprime to $q$, so the reduced denominator stays exactly $q$ around this orbit. An arbitrary seed with odd denominator can acquire an even denominator on its next step.

For the least nonnegative residue $r=N\bmod q$, the upper branch is characterized by $2r\ge q$. On this periodic orbit the next residue obeys

$$
  r' \equiv 3^h 2^{-1}r \pmod q.
$$

For $q>1$ coprime to 6 this is a finite map on units modulo $q$. Its cycles provide necessary branch words. The case $q=1$ contributes no positive periodic integer orbit, since its fractional parts would all vanish and every step would halve the seed.

## Exact search and certificate checks

1. Choose a denominator range, or choose individual denominators from divisors of $2^k-3^m$. Record the actual coverage. For each $q$, enumerate the cycles of the residue map on units. The enumeration visits at most $q$ residues per denominator.
2. Read one full residue cycle and compute its word. Starting at $C_0=0$, update $C_{i+1}=3^{h_i}C_i+2^i h_i$. For the full length $k$, compute $D=2^k-3^m$. Retain positive candidates with $m>0$ and $D>0$, and form $x=C_k/D$. This captures a genuine orbit even if its full period was initially a multiple of the period $k$ of its residues. The affine composition has slope $3^m/2^k\ne1$, and every positive iterate of that composition has the same unique fixed point.
3. Reduce $x$ exactly, match its denominator to $q$ and its numerator modulo $q$ to the starting residue. Recompute every original branch using the exact fractional-half test, apply the original affine step, check all intermediate values exceed 100, and check equality with the initial seed at the end. These checks distinguish an orbit of the original real map from a cycle of the residue map.
4. For a surviving candidate, preserve the rational seed and one exact period. A Lean disproof must verify the original step from its actual definition and derive failure of both alternatives in the canonical statement for that seed. Any verified period suffices when its entire orbit lies above 100.

An optional exact filter comes from multiplying $x_{i+1}/x_i$ around the orbit. If its minimum exceeds 100, then

$$
   1 < \frac{2^k}{3^m}
     = \prod_{h_i=1}\left(1+\frac1{3x_i}\right)
     < \left(\frac{301}{300}\right)^m.
$$

The filter can be checked by integer comparisons. A finite search yielding no witness would constrain only the denominators or periods covered. This document records the algorithm before execution.
