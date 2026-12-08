# Dyadic restrictions on additive cubes of singleton first-wrap agreements

If every vertex of a $k$-dimensional additive cube is a positive circumference where the singleton line and ring center agree at the first wrap, **at most 23 side lengths can fail to be divisible by 2^59**. The sides may repeat. When all 16 subset sums of four sides are distinct as integers, the circumferences at two of the corners differ by a nonzero multiple of 2^42.

Let $n+\sum_{i\in I}d_i$ be the circumferences for subsets $I\subseteq\{1,\ldots,k\}$. Here each $d_i$ is a positive integer. Every corner is even, so write $d_i=2h_i$. The rank-40 first-wrap calculation puts every half-size in a 28-element set $S$ modulo $2^{40}$. This applies also to the short circumferences via the exact singleton startup check. The earlier eleven-residue cube calculation and the true dyadic record obstruction appear in AFFINE-BOXES.md and AGREEMENT-PROGRESSIONS.md.

## How many directions can remain on reduction

Work modulo $P=2^{40}$. Delete the steps $h_i$ divisible by $P$, which have no effect on the reduced corners. For each possible root $a\in S$, enumerate the possible nonzero directions $s-a$ for $s\in S$. Add a direction to the current corner set $C$ if and only if $C+h\subseteq S$, then replace $C$ by $C\cup(C+h)$. Enumerate steps in sorted order with repetition. The following table counts rooted multisets of residues of directions. Each entry lists the number of multisets at each possible vertex count.

| Number of nonzero directions | Number of vertices and number of rooted multisets |
|---:|---|
| 0 | 1 vertex, 28 |
| 1 | 2 vertices, 756 |
| 2 | 3 vertices, 84<br>4 vertices, 968 |
| 3 | 4 vertices, 16<br>6 vertices, 126<br>7 vertices, 32<br>8 vertices, 88 |
| 4 | 8 vertices, 24<br>9 vertices, 18<br>10 vertices, 12 |
| 5 | No multisets |

A second enumeration starts at $S$ and forms all distinct nonempty intersections $C\cap(C-h)$ for nonzero shifts $h$. The numbers of nonempty sets at depths zero through five are 1, 159, 124, 49, 12, 0. Their largest sizes are 28, 14, 6, 3, 1, 0. Thus at most four half-steps have valuation below 40. A ten-residue example has initial phase 4 and steps 137438953472, 257698037760, 395136991232, 962072674304. This establishes sharpness for the finite screen.

## A signed binary carry

Suppose no two corners differ by $2^r\bmod 2^{r+1}$ in half-size. Set $v_i=v_2(h_i)$. Then

$$
\sum_{i:\ v_i\le r}2^{v_i}\le 2^r-1.
$$

Start with a separate signed sum for every eligible direction. Two sums of the same valuation $j<r$ can be replaced by a sum of valuation exactly $j+1$ on the union of their supports. Their odd parts are either equal or opposite modulo 4, so one of their sum and difference is 2 modulo 4 after division by $2^j$. Every surviving sum has coefficients in $\{-1,0,1\}$ by disjointness of the supports. The procedure preserves the total weight, since two terms of weight $2^j$ become one of weight $2^{j+1}$. A term reaching $r$ would give two cube corners whose difference is $2^r\bmod 2^{r+1}$. If this never happens, at most one term remains at each valuation below $r$, with total weight at most $2^r-1$. For a specified single $r$, this is the strongest possible restriction using just the valuations. When each eligible direction equals $2^{v_i}$, a total weight smaller than $2^r$ prevents every signed sum from equalling the forbidden residue.

Each odd singleton-front record at exponent $r$ forbids such an antipodal pair for the actual half-sizes. Use the published records at 40, 42, 46, 49, 53, 55, 56 and 57, as in RANK-40.md. No step can have one of these valuations. After the first four directions below valuation 40, the signed carry gives the remaining counts.

| Allowed half-step valuations | Maximum number of such sides | Next odd record |
|---|---:|---:|
| 41 | 1 | 42 |
| 43 to 45 | 7 | 46 |
| 47 to 48 | 3 | 49 |
| 50 to 52 | 7 | 53 |
| 54 | 1 | 55 |

The maxima sum to 19. Together with the initial four, they leave at most 23 directions of valuation below 58. The following bounds hold simultaneously.

| Circumference divisor | Maximum number of sides outside its multiples |
|---:|---:|
| 2^42 | 4 |
| 2^44 | 5 |
| 2^48 | 12 |
| 2^51 | 15 |
| 2^55 | 22 |
| 2^59 | 23 |

## Distinct integer corners

Every cube occupies at most ten half-size residues modulo $2^{40}$, including arbitrary zero directions in that quotient. The odd record at 40 forces all actual half-sizes lying in any one such residue to agree modulo $2^{41}$. Therefore, among $2^k$ distinct integer corners some fiber contains at least $\lceil 2^k/10\rceil$ points separated from each other by multiples of $2^{42}$ in circumference. The diameter is at least $(\lceil  2^k/10\rceil-1)2^{42}$. In particular a proper four-dimensional cube spans at least 4,398,046,511,104 circumferences.

Over a fixed base residue in $S$, every one of the eight later odd-record tests removes at least half the lifts to the next modulus. Up through half-size rank 58, each of the ten fibers therefore contains at most $2^{58-40-8}=1024$ residues. A proper cube also has diameter at least $(\lceil  2^k/10240\rceil-1)2^{59}$. All these conclusions restrict any actual cube of agreements. The modulo-$2^{40}$ examples belong to the finite screen.

## Agreement counts when individual directions have allowed valuations

At each of the five half-step valuations $41,45,48,52,54$, select $k_v$ sides with that valuation. Their odd multipliers can be chosen independently. The fraction of labeled corners that can be genuine agreements is at most
$
\prod_{v\in\{41,45,48,52,54\}}
 \frac{1+2^{-\lfloor k_v/2\rfloor}}{2}.
$
All additional even circumference increments may be arbitrary. A factor with no sides is 1. In particular, with $2s$ sides at each of the five valuations the bound is $\big((1+2^{-s})/2\big)^5$, which tends to $1/32$. Every one of the five individual valuations is allowed by the known screen.

For a group of $k$ half-steps of valuation $v$, divide by $2^v$ and consider the four residue classes of a random subset sum modulo 4. Let $a_0,a_1,a_2,a_3$ be the four integer multiplicities. The odd record at $v+1$ permits at most one member of each opposite pair. Thus the maximum fraction passing that test, for any fixed lower-bit origin, is at most $(2^k+|a_0-a_2|+|a_1-a_3|)/2^{k+1}$. The complex number $(a_0-a_2)+i(a_1-a_3)$ is a product of $k$ factors $1+i$ or $1-i$. Its real and imaginary absolute values sum to $2^{\lceil k/2\rceil}$. This gives the stated factor and is sharp for the single opposite-pair test.

Condition on the choices from all sides outside the five selected groups. Reveal the five groups in increasing order of valuation. Every later group has valuation greater than the odd record used for the present group. Its sides cannot change the current residue test. The bound for the present group therefore holds conditional on every earlier choice, and multiplication gives the claimed fraction. Labeled corners count with multiplicity when distinct subsets reach the same circumference.

The integer recurrence in `rank40-cube-bias.js` verifies the exact four-residue formula for all 189 sign multiplicities at group sizes 1 through 18.

## Reproduction

Run `node rank40-cubes.js rank40-independent.json` and compare the output with rank40-cubes.json. The signed-carry routine returns disjoint positive and negative supports. The checker verified 262,144 tests over every ordered four-direction input modulo 16 at the four possible valuations, producing 212,407 explicit signed corner differences.
