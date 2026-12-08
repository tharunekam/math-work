# Independent audit of the mixed 24-cell branch

The candidate mixed slopes reduce from seven to two and then to one. Both normalized distance values at the last slope have at most eight edges whenever their distance graph has the required positive-excess core. A frequent distance on an $n$-point set has more than $n$ edges, so this rules it out for $n\ge 11$.

The independent program uses rational arithmetic throughout. It reconstructs every possible edge directly by solving a quadratic for the two endpoint amplitudes. It then enumerates every maximal compatible clique containing the normalized center, with no core-based branch pruning. The source is [check.py](check.py) and the complete chart counts and witnesses are in [verified-grid-cliques.json](verified-grid-cliques.json).

## Normalization and the center

Write a noncentral site as $tA^iB^j$, where $A=1+\mathrm{i}$, $B=(3+\mathrm{i}\sqrt3)/2$, and $t\in\mathbb Q^\times$. Index $i$ modulo 4 and $j$ modulo 6. Multiplication by the inverse of any such site is a Euclidean similarity preserving the grid and dividing every squared distance by a positive rational. This follows from $A^4=-4$, $B^6=-27$, and $|tA^iB^j|^2=t^2 2^i3^j$.

The 24 classes have no duplicate nonzero sites. If $A^uB^v$ is rational then its argument gives $3u+2v\equiv0\pmod{12}$. Its squared norm $2^u3^v$ is a rational square, so $u,v$ are even. These requirements imply $4\mid u$ and $6\mid v$. Signed amplitudes cover both orientations. A point at zero has a rational squared distance to every grid point and hence is absent from all mixed-length edge graphs.

A graph with more edges than vertices has a nonempty 2-core with positive excess. Removing a degree-one vertex preserves the excess, and removing an isolated vertex increases it. In particular the remaining core contains a vertex of degree at least three, together with three neighbors in that same core. Normalizing such a vertex to $1$ justifies enumeration among the high-degree centers.

## Recovering all edges

Let $K,L$ be the squared generator norms of two classes and let their unscaled dot product be $a+b\sqrt3$. For a prescribed mixed squared length $U+V\sqrt3$, $V\ne0$, an edge between amplitudes $t,s$ satisfies

$
 ts=-V/$2b$,\qquad Kt^2+Ls^2=U+2a$ts$.
$

The case $b=0$ is impossible. With $T=ts$, the first amplitude is characterized by $w=t^2$ and

$
 Kw^2-$U+2aT$w+LT^2=0.
$

Enumerating every positive rational square root of each rational root $w$, together with both signs of $t$, gives $s=T/t$ and every edge. The independent checker substituted every pair back into the exact squared-distance formula. Across the 576 ordered cell pairs, 360 have a nonzero mixed coefficient. The two amplitude methods agree on all 3,264 directed admissible amplitudes. The normalized products and shifts in the original endpoint formula agree with the eight values obtained independently from all 360 mixed pairs.

The Galois map fixing $\mathrm{i}$ and negating $\sqrt3$ maps $A$ to itself and $B$ to $3/B$. It commutes with ordinary complex conjugation and is injective on sites and squared lengths. Therefore every pair incidence and its multiplicity are preserved. Under the single-rare hypothesis, the unique rare value is the diameter of each plane realization, since a planar diameter occurs at most $n$ times. An exceptional diameter seen in an enumerated subset must consequently dominate all observed squared distances in *both* embeddings. When every observed value already passes the current slope filter, the compatible-clique computation imposes no diameter-location hypothesis.

## Independent graph enumeration

For each possible exceptional observed diameter, form the compatibility graph of permissible pairs. Enumerate its maximal cliques containing the normalized vertex and then take the 2-core with respect to the prescribed distance edges. If $C$ is the positive core of an actual candidate and $K$ is the core after extending the candidate to a larger compatible clique, then $C\subseteq K$. Writing $W=K\setminus C$, all vertices of $W$ have degree at least two within $K$. Thus $2E(W)+E(W,C)\ge2|W|$, so the excess of $K$ is at least that of $C$. The normalized vertex retains its three core neighbors. The total number of distance edges can only increase. These observations make maximal-clique enumeration exhaustive for this particular obstruction.

| Frequent slopes allowed | Slopes surviving a positive core | Final normalized values |
|---|---|---|
| $37/20,2,61/28,34/15,5/2,7/2,4$ | $2,4$ | |
| $2,4$ | $2$ | |
| $2$ | $2$ | $1+\sqrt3/2,;2+\sqrt3$ |

The last two distance graphs each have 60 nonisolated sites and 72 possible edges prior to imposing compatibility. The final rounds respectively enumerated 851 and 1,614 maximal cliques over all diameter choices. For each distance, ten clique occurrences retained positive excess and a degree-three normalized vertex. The largest number of prescribed-distance edges among them was eight. The sharpness here refers to this compatibility calculation. A displayed eight-edge witness supplies no assertion that the entire witness itself has only one rare distance.

The geometric exclusions used before this finite audit are the seven-slope necessity and the field-recovery theorem, which supplies a frequent irrational squared length when a mixed configuration of at least eleven sites has at most one rare length. This computation leaves configurations outside the specified grid to the other parts of Erdős 132. [Field recovery](https://github.com/tharunekam/math-work/commit/e6f2bc93352e8c81ffebf6b778651a85d94a7560)
