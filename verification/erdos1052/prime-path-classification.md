# A cyclotomic Euler product on one prime path

Let a path start at an integer $p>1$. Each edge takes $v$ to $mv-1$, where $m$ is an even integer at least two. Both endpoints count in the Euler product $W=\prod_v(v+1)/v$, and a path may have zero edges.

**Classification.** Suppose $L\ge1$, $q\ge3$ is odd, $X=2^L$, and the path starts at $2X-1$. A path with all vertices prime can have
$$
  W=\frac{(X+1)X^{q-1}}{X^q+1}
$$
exactly for the following parameters. Each listed path realizes the indicated value.

| L | q | Vertices | W |
|---:|---:|:---|:---|
| 1 | 3 | 3 | 4/3 |
| 1 | 5 | 3, 11 | 16/11 |
| 1 | 7 | 3, 11, 43 | 64/43 |
| 2 | 3 | 7, 13 | 16/13 |

In particular, at the W154 prime-power scale $L=2^t q^j$ with $t\ge1$ and $j\ge0$, only $t=1,j=0,q=3$ survives. The result permits arbitrary even edge multipliers, including multipliers that contain side factors. Applying it to a unitary perfect number requires separately identifying an entire component with such a path and proving the displayed product identity for that component.

## A forbidden vertex bounds the product at every path length

Write $v_0=p$ and $v_i=m_i v_{i-1}-1$. Cancellation gives $W=(p+1)\prod_{i=1}^h m_i/v_h$ on an $h$-edge path. Every vertex $v_i$ is at least $x_i=2^i(p-1)+1$, so the product is at most $2^h(p+1)/x_h$. This last expression increases strictly to $(p+1)/(p-1)$.

Suppose the path avoids $z=x_k$ with $k\ge1$. Shorter paths already have $W<2^k(p+1)/z$. On any longer path there is a first nonminimal multiplier after some $x_i$ with $i<k$. Its child in the direction of traversal is $y\ge4x_i-1$. All vertices from $y$ onward contribute strictly less than $(y+1)/(y-1)\le 4x_i/(4x_i-2)$. Multiplying by the exact product through $x_i$ gives
$$
 W<\frac{2^{i+1}(p+1)}{2^{i+1}(p-1)+1}\le\frac{2^k(p+1)}{z}.
$$
The supremum for avoidance of this one vertex is exact. Take $k-1$ minimal edges, then one edge of factor four, then $r$ minimal edges. For $T=2^{r+1}$ the endpoint is $Tz+1$ and the product is $T2^k(p+1)/(Tz+1)$. The path avoids $z$ and these products approach the displayed cap. Primality of all vertices can impose further restrictions.

## Excluding every L at least three

Put $c_i=2^i(X-1)+1$, so $c_1=2X-1$ is the starting vertex. If a composite $c_i$ occurs with $1\le i\le L$, the forbidden-vertex argument bounds the path product strictly below $BX/[B(X-1)+1]$ with $B=2^i\le X$. If the composite is the starting vertex, there is no admissible path. For $q\ge3$ the requested cyclotomic ratio is at least this bound. After multiplication by the positive denominators, the difference in the two numerators is
$$
 (X+1-B)X^{q-1}-BX\ge X^2-BX\ge0.
$$

For $L=3,4,5,6,7,8,9,10$, respective pairs $(i,d)$ of an index and a proper divisor of $c_i$ are $(1,3),(3,11),(1,3),(2,11),(1,3),(1,7),(1,3),(1,23)$. For $L\ge11$ with nonzero residue $r=L\bmod10$, use $d=11$. For $r=1,\ldots,9$, respectively take $i=5,7,8,3,9,2,6,4,1$. Direct calculation modulo 11 verifies these entries, and $2^{10}\equiv1\pmod{11}$. In the remaining case $L=5D$. Set $i=2D-1$. The integer $2^D+1$ divides both $X+1$ and $2^{2D}-1$, hence divides $c_i$ by the identity $c_i+(2^{2D}-1)=2^i(X+1)$. It is a proper divisor. This last argument works for $L=Ds$ with any odd $s\ge3$.

## The two small scales

For a fixed prefix with product $R$, a possible next prime $y$ permits at most $R(y+1)/(y-1)$ as a strict upper bound for every continuation through $y$. The lower bound $R(y+1)/y$ follows from positivity of all further factors.

At $X=4$ every full product is less than $256/205$. From 7 only the successor 13 needs examination. All successors at least 27 give a strict bound of $(8/7)(28/26)=16/13<256/205$. From 13, the choices 25, 51, 77 and 129 are composite, and only 103 needs examination. From 103, the first two candidates 205 and 411 are composite. At the last two prefixes, every remaining larger continuation is bounded by $96/77<256/205$, by inserting $y=155$ and $y=617$ in the upper bound. All three prefix products themselves are smaller than $256/205$. The requested ratio at $q=5$ equals $256/205$ and increases with $q$. The listed path attains the $q=3$ value.

At $X=2$ no path product lies in $[256/171,3/2)$. The table exhausts the possible next even multipliers. The last column gives the first multiplier from which the strict upper bound for all larger continuations is at most $256/171$.

| Current path | Current product | Smaller candidate successors | First pruned multiplier |
|:---|:---|:---|---:|
| 3 | 4/3 | 5 already exceeds 3/2. Examine 11 and 17. | 8 |
| 3, 11 | 16/11 | 21 and 65 are composite. Examine 43. | 8 |
| 3, 11, 43 | 64/43 | 85 and 171 are composite. Examine 257. | 8 |
| 3, 11, 43, 257 | 384/257 | 513 is composite. | 4 |
| 3, 17 | 24/17 | 33 is composite. | 4 |

The requested ratio at $q=9$ is $256/171$, increases with $q$, and stays below $3/2$. The remaining odd exponents are realized by the displayed paths.

The [independent integer replay](prime-path-classification-replay.py) checks the exceptional paths, the small search trees, and the modular divisors. The derivation of the terminal obstruction and the cyclotomic target builds on [W154's single-terminal analysis](../../research/math-fleet/workers/w154/valuation53/cyclotomic-suppliers/SINGLE-TERMINAL-PARTS.md). The [canonical Cunningham-chain proof](https://github.com/lefttosolve2/open-math-agents/blob/a7c5c7981afb733c759706e30dc268616e5aa6a9/reductions/Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H1.R2.lean#L227) already contains the fixed-seed Fermat obstruction.
