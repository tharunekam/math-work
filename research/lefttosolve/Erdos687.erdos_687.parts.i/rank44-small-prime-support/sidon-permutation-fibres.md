# Permutations of a Sidon set in separate residue coordinates

Let $H$ be a Sidon set of $k\ge2$ integers, so an equality of two sums from $H$ identifies the unordered pair, including repetitions. For each of $k$ coordinates choose an odd prime greater than twice the diameter of $H$. Let $P$ consist of the coordinate tuples obtained by permuting all $k$ distinct symbols of $H$. Coordinatewise invertible affine changes preserve the assertions below after translating the reflected copy accordingly. In an extra cyclic coordinate put one copy of $P$ at $a$ and a translate of $-P$ at $b$. Assume $a-b$ has order greater than two. Write $S$ for the union, with $|S|=2k!$.

**Energy.** The number of ordered solutions to $x+y=z+w$ in $S$ is
\[
 E(S)=6(k!)^2\sum_{j=0}^{k}\frac{(-1)^j(k-j+1)}{j!}
       \sim \frac{3}{2e}\,k|S|^2 .
\]
To see this, take two permutations and form their ordered coordinate differences. A nonzero entry identifies both symbols in order. If $f$ coordinates agree, the same vector has exactly $f!$ representations in $P-P$, including $f=k$ for the zero vector. Writing $D_m$ for the derangement numbers gives
\[
 E(P)=k!\sum_{f=0}^{k}\binom{k}{f}D_{k-f}\, f!
     =(k!)^2\sum_{j=0}^{k}\frac{(-1)^j(k-j+1)}{j!}.
\]
In the within-copy differences both copies produce exactly the same representation function, contributing $4E(P)$. Each direction of crossing contributes the sum energy of $P$, which equals $E(P)$ by the energy identity. The three extra-coordinate classes $0,a-b,b-a$ are distinct, giving the factor 6.

**Progressions and cubes.** The set has no nonconstant three-term progression. Projection to the extra coordinate would otherwise have to stay in one copy, and a repeated summand in each coordinate then forces equality throughout. Its largest affine cube has dimension $\lfloor k/2\rfloor+1$. At most one of its nonzero directions can switch copies. In a within-copy square, the Sidon condition forces the supports of the two directions on the $k$ coordinates to be disjoint. Every internal direction changes at least two coordinates of a permutation. This proves the upper bound even when a cube was originally defined with repetitions allowed. For the lower bound, start with any permutation and swap $\lfloor k/2\rfloor$ disjoint pairs independently. In the other copy use the reflection of each diagonally opposite vertex. A vertex plus its diagonally opposite vertex is constant, so the last direction is common to the entire first cube.

When $k=2t$, the number of maximum cubes as vertex sets is exactly
\[
 \frac{(k!)^2}{4^t t!}.
\]
All $t$ internal directions then have support exactly two and cover every coordinate. They act as disjoint swaps. There are $k!/(2^t t!)$ partitions of the coordinates into pairs, with $k!/2^t$ permutation orbits in each partition. The direction supports can be read from the minimum-support differences between vertices of this orbit, so different partitions cannot produce the same vertex set. At every coordinate an internal edge changes its value. Its ordered difference fixes the reflected edge uniquely, showing that each orbit has exactly one extension to the second copy. The formulas give energy 7,632 and 18 maximum cubes on specializing to the four free rank-44 primes.

The hypotheses concern the free-coordinate alphabet and its reflected core phases. Their use for the rank-44 gap starts follows directly from the certified four-hole set, the prime threshold, and the core-residue comparison in [Positions of the extremal rank-44 gaps](extremal-starts.md).

[All affine cubes in every dimension](cube-face-counts/README.md) gives the complete face numbers, including the odd-alphabet maximum and the limiting fraction of cubes that cross between the two layers.
