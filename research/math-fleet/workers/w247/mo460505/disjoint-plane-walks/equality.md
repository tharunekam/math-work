# The planes attaining the rooted upper bound

Let $t(P)$ count the triangles of mutually disjoint planes through $P$. The [spectral estimate](spectrum.md) gives $t(P)\le8400$ for each individual plane: the diagonal of $A^3$ is at most $240^3/1463-26^3(132/1463)+64(1536/11)=16800$.

Suppose $t(P)=8400$. With $F$ the projection off the point stars, $FAe_P$ attains the upper Rayleigh bound $64$ of $A$ on this space. Consequently $FAe_P$ has eigenvalue 64 (or vanishes), $(A^2-64A)e_P=(6J+18G)e_P$, and
$$w=L^t FAe_P$$
attains equality in the local Gram bounds. This last claim follows also by applying $LL^t$ to $FAe_P$; on the complement of the point stars its eigenvalue is 52.

For every line neighbor $B$ of $P$, put $l=B\cap P$. Equality of the sum of positive semidefinite local Gram forms implies equality for $B$. Within $B$ this says that the sum of $w$ on the six local lines through a point is constant across its thirteen points. Indeed the nonconstant part of the local point Gram form is the squared norm of the projection of $M_B^tw$ off constants. The line value $w_\ell$ is $2m_\ell+(12/5)|\ell\cap P|$ plus a constant, taking $m_\ell=0$ on lines meeting $P$. This follows from the formula for $\Pi$ in the spectral proof and $(L^tG)_{\ell P}=13+12|\ell\cap P|$. On a point of $l$ the incidence sum of $|\ell\cap P|$ exceeds that at an exterior point of $B$ by five. Thus the ten exterior points of $B$ each have sum of $m_\ell$ equal to six on their three exterior lines of $B$. The ten-by-ten local point-line incidence matrix $M$ satisfies
$$M(m-2\mathbf1)=0.$$

The [integer local table check](local-lines.mjs) computes the following absolute determinants for every deleted line in the two STS(13) planes.

| Local plane | Absolute determinant with multiplicity |
| --- | --- |
| Cyclic | 12 (13 lines), 21 (13 lines) |
| Noncyclic | 0 (4 lines), 12 (1 line), 15 (3 lines), 21 (6 lines), 24 (9 lines), 33 (3 lines) |

For each singular case a nonzero row of cofactors certifies rank nine. Its primitive kernel vector has three $+1$, three $-1$ and four zero entries. Every exterior line under consideration satisfies $m_\ell\ge1$, since $B$ is a line neighbor of $P$. Therefore each such local list is either all twos, or consists of three ones, three threes, and four twos. In particular $m_\ell=4$ is impossible at a rooted equality plane in every mixture. If $j$ of the 312 adjacent planes have a nonconstant list, there are exactly $3j$ outside lines with $m_\ell=1$ and $j$ with $m_\ell=3$: each such line is counted once for each of its $m_\ell$ adjacent planes. The other positive multiplicities are two.

If all 312 shared-line matrices are nonsingular, every exterior line has $m_\ell\in\{0,2\}$. Fix any point $x$ outside $P$. Of its 66 lines, thirteen run through the points of $P$. The other 53 have total multiplicity 78, as the 26 planes spanned by $x$ and a line of $P$ each supply three exterior lines through $x$. Hence fourteen of the 53 directions have multiplicity zero. In the $2$-$(66,6,1)$ direction design at $x$, the 13 directions to $P$ form a section. There are 26 blocks meeting this section in three, 91 meeting it in one and 26 missing it. A zero direction is on no three-secant block by definition, and on no zero-secant block since its physical line has $2m_\ell=0$ planes missing $P$. All fourteen directions therefore lie exclusively on the 91 one-secant blocks. They give $14\cdot13=182$ incidences and $\binom{14}{2}=91$ pairs on these blocks. The variance of the block intersection size is zero, so every one of the 91 blocks contains two and the other blocks contain zero. This is a 14-hyperoval.

In particular, in an all-cyclic geometry every equality plane forces a 14-hyperoval at all 120 points outside it. The [six concrete design weight enumerators](../disjoint-plane-midpoint-flags/) provide an independent local obstruction wherever their minimum binary dual weight exceeds fourteen.

The two local block tables are the [S(2,3,13) catalogue of Vedran Krčadinac](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html).