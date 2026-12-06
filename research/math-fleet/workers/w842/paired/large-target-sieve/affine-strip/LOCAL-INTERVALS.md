# Bounded residue intervals for Erickson’s conjecture

For every integer $m\ge56{,}063{,}259$ and every integer $c>m$, an exact $c$-coloring of the edges of the countably infinite complete graph can avoid all infinite cliques using exactly $m$ colors. The finite computation below covers the near range $m<c\le626m$. The independently verified uniform construction supplies $c\ge626m$. A second set of intervals certifies $m<c\le800m$ for every $m\ge83{,}354{,}349$. [Uniform far-range theorem, pinned verifier](https://github.com/tharunekam/math-work/blob/ea01c7c82a26bf1823565bbe9f9c241338088907/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/uniform-626.mjs)

The previous all-$c$ result covers $m\ge6{,}310{,}712{,}125$. Its far-range ingredient covers every $c\ge800m$ already when $m\ge8{,}378{,}372$. The work here is the near range below the previous upper endpoint, using bounded intervals of integers in prescribed residue classes. The construction of the coloring uses the rainbow bipartition of Ranđelović and the finite affine-plane argument. [Prior all-$c$ threshold](../occupancy-field-bound.md) · [Prior far range](../../affine-grid/direction-cycle/occupancy-800.md) · [Finite-plane construction](../field-directions.md) · [Ranđelović, *Exactly Colored Complete Subgraphs of Infinite Graphs*](https://arxiv.org/abs/2512.04233)

## What one interval certifies

Fix the upper endpoint $e$, the ratio $K$, and a set of distinct prime anchor sizes $a>K$. Let $A$ be their maximum and $a_0$ their minimum. The product of these primes exceeds $(K-1)\cdot 6{,}310{,}712{,}125$. For each positive $g\le(K-1)e$, at least one of them therefore satisfies $a\nmid g$.

Choose a prime $q$ and write $u=e-q-2$. In the interval $[u,z]$, require at least one integer having no prime factor at most $A$ in every nonzero residue class modulo each candidate $a$. Also check $Aq<u$, $q^2\ge e$, $(a_0-1)u>(K-1)e$ and $z+2\le e$.

Given $z+2\le m\le e$ and $m<c\le Km$, set $g=c-m$. Choose an allowed $a\nmid g$ and such an integer $L\equiv-g\pmod a$. Define
$$
b=(L+g)/a,\qquad r=m-1-L.
$$
These are integers with $1\le r\le q+1$. We have $g<(a-1)L$, hence $b<L\le z<m\le e\le q^2$. Since $g>0$, $ab=L+g>L>Aq\ge aq$, giving $b>q$. Finally $\gcd(L,a!)=1$ and $1+ab+r=c$. These are precisely the conditions for the following coloring.

Place $a$ anchors in the first class and $b$ anchors in the second. Give every cross edge a private color. Place the second class at distinct points of $\mathbb F_q^2$ and map its $q+1$ directions onto $r$ fresh colors. Give every remaining edge one baseline color, including all edges to the infinite tail. A set of more than $q$ points sees every direction by the pigeonhole principle on the $q$ parallel lines. The full coloring therefore uses $c$ colors. If an infinite clique selects $x,y$ anchors of the two classes and sees $d\le r$ colors inside the second, its palette is $1+xy+d$. Equality to $m$ forces $xy\ge L>aq$, so $y>q$, $d=r$, and $xy=L$. If $x=1$ this contradicts $y\le b<L$. If $2\le x\le a$ a prime factor of $x$ divides $a!$ and cannot divide $L$.

## Endpoints and finite checks

| Ratio | Candidate prime anchor sizes | Inclusive lower target | Intervals | Largest witness span |
|---:|---|---:|---:|---:|
| 626 | 631, 641, 643, 647, 653 | 56,063,259 | 3,570 | 82,211 |
| 800 | 809, 811, 821, 823, 827 | 83,354,349 | 4,361 | 101,401 |

Both lists start from the upper endpoint $6{,}310{,}712{,}125$. Each row of the endpoint file records $K,e,q,z$. The next upper endpoint must equal $z+1$. Thus every integer in the claimed ranges belongs to a certified interval. [Complete endpoint data](./local-intervals.csv)

The generator chooses the largest prime $q\le(e-3)/(A+1)$ and scans odd numbers from $u$ upward. It erases the progressions divisible by every odd prime through $A$. It records the first surviving integer in each nonzero residue for each modulus, and takes $z$ to be the last of these first witnesses. The independent verification constructs a new array indexed by *all* integers in the recorded interval, crosses out multiples of every prime including two using ceiling division, and traverses backward. Both methods give the same first witness for each individual residue. An empty residue or a gap between target intervals fails the check.

For each ratio, the report commits to every canonical witness as a SHA-256 stream. In CSV order, iterate the moduli in their listed order and then the residues $1,\ldots,a-1$. Append the unsigned four-byte little-endian offset $L-u$ of the first witness. This reconstructs the actual integer $L$ from the corresponding endpoint row. The report also hashes the full endpoint CSV. Run `node local-intervals.mjs` and compare its JSON output to [verified-local-intervals.json](./verified-local-intervals.json). These are mathematical and finite-arithmetic certificates. The packet has no native Lean theorem for the two new intervals.
