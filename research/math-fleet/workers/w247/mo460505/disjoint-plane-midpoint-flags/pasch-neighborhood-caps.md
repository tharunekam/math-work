# The signed Pasch graph of the 66 directions

Fix a point $a$ of a putative 133-point system. Make a graph $G_a$ on the 66 physical lines through $a$. Join two when they occur together in a Pasch. They determine their unique 13-point plane, and the local model check shows that at most one Pasch contains both. For two adjacent lines $e=\{a,z,b\}$ and $f=\{a,p,q\}$, label their points so that $p\in C_z(e)$ in the [skew-line notation](skew-line-six-planes.md). Then $q=ap\in C_b(e)$ and $z\in C_p(f)$. Indeed the Pasch consists of $e,f$, the line $b,p,bp$ and the line $z,q,bp$. Thus every edge carries a canonical bijection of the two endpoints other than $a$. Ordering these endpoint pairs gives a symmetric signed adjacency matrix, with a sign change at a vertex if its order is reversed.

The neighborhood $N(e)$ consists exactly of the root lines carrying a point of $C_z(e)$, independently of which of the two endpoints $z,b$ is distinguished. The 143 six-direction blocks of the residual Steiner $2$-$(66,6,1)$ account for every edge once. In the all-cyclic case each block induces the six-vertex graph given by a triangle with one pendant edge at each triangle vertex. The triangle sign product is positive. In the noncyclic model the local degree sequences at the 13 roots are $111122$ six times, $011112$ three times, $011123$ three times, and $000222$ once. Only the last has a triangle, again of positive sign.

## The parity bound for opposite caps

Suppose every two exterior planes at every center have at most six common directions. The [seven-direction alternative](skew-line-six-planes.md) then says $C_z(e)\cup\{a,b\}$ and $C_b(e)\cup\{a,z\}$ are physical caps. Take any plane $U$ on $a$ outside the pencil on $e$. Multiplication by $a$ exchanges $U\cap C_z(e)$ and $U\cap C_b(e)$, pairing their points on distinct rays. Each of these sets therefore has at most **four** points.

Here is a proof in any STS(13). If five rays each supply two opposite points to two caps, delete the sixth line through $a$. Its ten exterior points then split into two five-point colors. The ten lines wholly exterior to the deleted line must each be mixed and hence use exactly one same-color pair. The two colors have $2\binom52=20$ such pairs. The remaining ten must be edges in the three perfect matchings on the exterior points induced by the three points of the deleted line. The $a$-matching has only opposite colors. All ten edges of the other two matchings must therefore be monochrome. Their union consists of even cycles, which cannot partition a class of size five. Taking any five also excludes six.

Consequently every vertex $e$ outside a residual block $U$ satisfies $|N(e)\cap U|\le4$. The same local graphs give at most three neighbors in any block containing $e$. The [enumerator](pasch-neighborhood-caps.cjs) independently checks the cap statement against all $3^6$ signed subsets at every root of both models and records the number of selections of each size in its [receipt](pasch-neighborhood-caps.json).

## Four-neighbor blocks and an extremal 40-point arc

Suppose all planes are cyclic. Write $t$ for the number of the 13 planes on a physical line $e$ in which $e$ belongs to three local Pasches. It has one local Pasch in each other plane, so its global degree in every $G_a$ for $a\in e$ is $d=13+2t$. These are the local line counts of the [physical-line Pasch variance calculation](pasch-line-variance.md). For each of the 130 blocks $U$ off $e$ set $v_U=|N(e)\cap U|$. Each neighbor lies on 12 such blocks. Two neighbors share one such block exactly when they occur in different blocks of the pencil on $e$. This gives
$$
\sum_Uv_U=12d,\qquad
\sum_Uv_U(v_U-1)=d(d-1)-6t.
$$
Under the six-direction cutoff, let $n_4(e)$ denote the number of these blocks where $v_U=4$. Since $v(v-3)\le4{\bf1}_{v=4}$ for $0\le v\le4$,
$$
4n_4(e)\ \ge\ d(d-1)-6t-24d
 =d(d-28)+39 .
$$
For odd $13\le d\le39$ this implies $n_4(e)\ge3(d-25)/2$. The 143 induced graphs each have six edges, and hence $\sum_e d=1716$. At every root $a$ there must therefore be at least **99** ordered vertex/block pairs with $e\notin U$ and $|N(e)\cap U|=4$. The individual floors for $d=27,29,\ldots,39$ are $3,17,33,51,71,93,117$.

In **either** mixture of local models, if one physical line $e$ belongs to 39 Pasches, all 13 local counts there are three. Now $\sum_Uv_U(v_U-1)=39\cdot38-13\cdot6=36\cdot39=3\sum_Uv_U$. Equality and the four-neighbor bound force $v_U\in\{0,4\}$ everywhere outside its pencil. Exactly 117 of the 130 such blocks have four neighbors. Every block on $e$ has three, so $N(e)\cup\{e\}$ is a 40-point $(0,4)$-arc in the direction design. Its complement has 26 points and contains 13 complete blocks. Through a complementary point exactly ten blocks meet the 40-point arc and three miss it. Consequently there are $26\binom32=78=\binom{13}2$ intersecting pairs of the 13 full blocks. Each pair meets in at most one point, so they all meet and the 26 complementary points are the triples of a dual STS(13).

Such bare designs with a 40-point maximal arc are known. See R. H. F. Denniston, “A Steiner system with a maximal arc,” *Ars Combinatoria* 9 (1980), 247–248, and [Adriaensen, Goryainov, Konstantinova and Krčadinac, §3](https://arxiv.org/abs/2609.26607). The conditional conclusion here additionally identifies that arc with the neighborhood of one physical line, at each of its three centers, and gives its endpoint matchings.
