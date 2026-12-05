# Uniform crops of cyclic Sidon rulers

Let a cyclic Sidon set have $k$ marks modulo $M$. For every $1\le m\le k$, one can crop $m$ of its marks to an ordinary integer Sidon set in $[1,N]$, where

$$N=1+\left\lfloor\frac{\max(0,2(m-1)M-k(k-1))}{2k}\right\rfloor.$$

Cyclic translations, invertible multipliers and omission of marks from Bose–Chowla and Singer rulers are classical techniques. Dimitromanolakis discusses them in Chapter 5 of *Analysis of the Golomb Ruler and the Sidon Set Problems, and Determination of Large, Near-Optimal Golomb Rulers* (2002). [Thesis](https://www.cs.toronto.edu/~apostol/golomb/main.pdf#page=61)

## Proof

Order the marks around the cycle. For a fixed lag $j=m-1\ge1$, let $d_i$ be the clockwise distance from mark $i$ to mark $i+j$, with cyclic indexing. Every individual gap contributes to exactly $j$ of the distances, so their sum is $jM$. The $k$ distances are distinct by the modular Sidon property. If $b$ is the minimum, the distances in sorted order are at least $b,b+1,\ldots,b+k-1$. It follows that $2kb+k(k-1)\le2jM$. Translating the first mark in the minimizing interval to 1 produces $m$ marks in $[1,b+1]$, including both endpoints. Additive equalities between the integer representatives descend modulo $M$, where the Sidon hypothesis applies. The case $m=1$ uses a singleton.

For a prime power $q$ the Bose–Chowla construction supplies $k=q$ and $M=q^2-1$. When $j=m-1\ge1$, the exact endpoint for odd $q$ is $jq-(q-1)/2$. For even $q$ it is $jq-q/2+1$ for $2j\le q$, and $jq-q/2$ for $2j>q$.

## Square deficits

Write $h(N)$ for the largest size of a Sidon subset of $[1,N]$. For any prime powers $p\le n\le q$,

$$h(n^2)\ge\max(p+1,2n-q+1)= n+1-\min(n-p,q-n).$$

The first term follows from the existing closed-period Bose–Chowla lift. For the second, assume $n<q<2n$, put $j=2n-q$, and crop the upper ruler to $j+1$ marks. Its endpoint is at most $jq=n^2-(q-n)^2\le n^2$. At $q=n$, use the closed-period lift, and when $q\ge2n$, use the first term. In particular, if $n\ge2$ and $h(n^2)+d\le n$, the closed interval $[n-d,n+d]$ contains no prime power. A uniform subpolynomial deficit bound at all orders still requires information outside the bracketing construction.

The Lean source uses `SingerCyclicLags.sum_distance`, `SingerCyclicLags.lag_injective`, `CanonicalLindstrom.sum_ge_tri`, `WindowOscillation.window_count_le_extremum` and `BoseChowlaField.quadratic_ruler_data`. Run `node verify_cyclic_lag_crop.mjs 30` in the source directory to regenerate the independent finite replay.
