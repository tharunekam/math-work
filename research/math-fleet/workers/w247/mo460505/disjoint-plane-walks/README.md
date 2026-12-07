# Walk divisibility and disjoint plane triangles

In any finite Steiner space with 133 points, three points on a line, and thirteen points on each plane, let $A$ be the adjacency matrix of disjoint planes. For **every** pair of planes and every $m\ge1$, the number of length-$m$ walks between them in the disjointness graph is divisible by $2^{m-1}$. More precisely, at every length
$A^m\equiv 2^{m-1}A\pmod{2^m}.$
The exact power of two dividing the walk count between any two disjoint planes is therefore $2^{m-1}$.
Two disjoint planes have $2\pmod4$ common disjoint planes. Two intersecting planes have $0\pmod4$. In particular every disjoint pair extends to at least two disjoint triples. Across the whole geometry, at least **1,911,656 unordered triples of pairwise disjoint planes** are required. The [spectral bound and path counts](spectrum.md) give an upper bound of **4,096,392**, together with connectivity and diameter at most three.

These conclusions use only the parameters and plane incidence. The prior [binary incidence calculation](../incidence-smith/README.md) proved that the disjointness matrix has binary rank 132 and square zero. The calculation here gives an integer identity and the higher-power consequences.

## Incidence calculation

Every noncollinear triple determines one plane. There are 13 planes through a line, since dividing the 130 points outside that line into groups of ten counts its planes. Each point has 66 incident lines and 143 planes. In total there are 2,926 lines and 1,463 planes. Each plane is an STS(13), with 26 lines and six lines at each point.

Let $P$ and $L$ be planes-by-points and planes-by-lines incidence matrices. Let $G=PP^t$ be the point Gram matrix, let $C=LL^t-26I$ be adjacency of distinct planes sharing a line, put $H=C+6I$, and use $J$ for an all-ones matrix of the dimensions required. The three possible intersection sizes for distinct planes are 0, 1 and 3. On the diagonal $G$ is 13. Consequently
$$A=2H+J-G.$$

A plane has 312 line-neighboring planes. Through an outside point there are 26 of these, one for each of its lines. An inside point belongs to 72 of them, from its six lines and twelve other planes per line. It follows that
$$CP=26J+46P,\qquad HG=338J+52G,\qquad HJ=318J.$$
The point pair counts give $P^tP=130I+13J$, hence $G^2=130G+2197J$. Also $GJ=1859J$ and $J^2=1463J$. In particular $G,H,J$ commute. Substitution gives the exact integer identity
$$\boxed{A^2=4(C+6I)^2-78G-138J.}$$

Reducing modulo four gives $A^2\equiv 2(G+J)\equiv2A$. More explicitly, let $c(P_1,P_2)$ be the number of common line-neighboring planes of two distinct planes. Their number of common disjoint planes is $4c-138$ if they are disjoint, $4c-216$ if they meet at a point, and $4c-324$ if they share a line. In the three cases, respectively, $c\ge35,54,81$.

For the all-length assertion put $K=J-G$. Both $JH=318J$ and $GH=338J+52G$; hence $KH=-20J-52G$ lies in $2\mathbb ZJ+2\mathbb ZG$, and so does $KH^m$ for every $m\ge1$. We also have
$$\tfrac12 AJ=120J,\qquad \tfrac12 AG=169J-13G.$$
Inductively write
$$\frac{A^m}{2^{m-1}}=2H^m+u_m J+v_m G$$
with both scalar coefficients odd. At $m=1$ use $(u_1,v_1)=(1,-1)$. Multiplication by $A/2$ sends $2H^m$ to $2H^{m+1}+KH^m$. The last summand has even coefficients. The other two terms contribute $(120u_m+169v_m)J-13v_mG$, with both coefficients odd again. Reduction modulo two gives $J+G\equiv A$ throughout.

## Rooted triangle identity

Fix a plane $P_0$. A physical line $\ell$ disjoint from this plane belongs to thirteen planes. Let $m_\ell$ count those meeting $P_0$ in a line. Counting the thirteen points of $P_0$ on the thirteen planes through $\ell$ shows that precisely $2m_\ell$ of these planes are disjoint from $P_0$; in particular $0\le m_\ell\le4$. There are 2,120 such exterior lines, since each of the thirteen points of $P_0$ belongs to sixty lines not contained in $P_0$. The 312 line neighbors of $P_0$ each contain ten lines disjoint from their intersection line. Therefore
$$
\sum_\ell m_\ell=3120.
$$

For $Q$ disjoint from $P_0$, its number of common line neighbors with $P_0$ is $c(P_0,Q)=\sum_{\ell\subset Q}m_\ell$. Each common neighbor meets $Q$ in one line, and every summand counts precisely the planes supplying that line. Sum over all 240 choices of $Q$ and use the multiplicity $2m_\ell$ of each exterior line. The result is $\sum_Q c(P_0,Q)=2\sum_\ell m_\ell^2$.

Each triangle of the disjointness graph through $P_0$ occurs twice on summing the common-disjoint-plane counts $4c(P_0,Q)-138$. Write $n_i$ for the number of exterior physical lines with $m_\ell=i$. Then the exact number of triangles through $P_0$ is
$$
t(P_0)=4\sum_\ell m_\ell^2-16560
       =3920+8(n_0+n_3+3n_4).
$$
For the last equality, sum $(m_\ell-1)(m_\ell-2)$ over the 2,120 lines and use their total multiplicity. Every plane therefore lies in at least 3,920 triples of mutually disjoint planes. Since $3T=\sum_{P_0}t(P_0)$, the global triple count $T$ is divisible by eight and is at least the next multiple of eight above $1463\cdot3920/3$, namely **1,911,656**.

## Spectrum and an independent triangle estimate

Directly multiplying the incidence identity by $P$ gives $AP=26J-26P$. The constant vector has eigenvalue 240. The point contrasts, of dimension 132 because $P^tP$ is nonsingular, have eigenvalue $-26$. On the orthogonal complement of the 133 point stars the term $J-G$ vanishes, so
$$A/2=H=LL^t-20I.$$
All eigenvalues on this 1,330-dimensional complement are at least $-20$. Every eigenvalue of $A/2$ is an algebraic integer. This follows also from $(A/2)^2-A/2=D$, since $D$ is an integer matrix.

Write $x_1,\ldots,x_{1330}$ for the complement eigenvalues of $A/2$. The full trace is zero and the diagonal of $A^2$ is 240. Removing the eigenvalues 120 and $-13$ (the latter with the exhibited 132-dimensional point-contrast space) gives
$$\sum x_i=1596,\qquad\sum x_i^2=51072.$$
For every $x_i$, $(x_i+20)(x_i-a)^2\ge0$. The optimal $a$ for this quadratic-moment bound is
$$a=\frac{51072+20\cdot1596}{1596+20\cdot1330}=\frac{156}{53}.$$
Thus $\sum x_i^3\ge-41189568/53$. Each triangle is counted six times by the trace of $A^3$. Restoring the 133 point-star eigenvalues gives
$$T\ge\frac43\left(120^3-132\cdot13^3-\frac{41189568}{53}\right)
=\frac{46698960}{53}.$$
Finally $3T$ is the sum of the common-neighbor counts over the $1463\cdot240/2=175560$ edges. Each summand is two modulo four, so $T$ is a multiple of four. The spectral estimate alone gives **881,116** after rounding.

## Consequence for two planes meeting at a point

Suppose $P_1,P_2$ have exactly one common point $z$. Among their common line neighbors exactly 36 contain $z$, one for each choice of a line through $z$ in each plane. If $q$ denotes the remaining common line neighbors, the number of planes disjoint from both is $4q-72$. In particular at least 18 pairs of lines, one in each of $P_1,P_2$ and neither through $z$, must be coplanar. This applies to every pair in a fan of eleven planes intersecting only in the center, without an automorphism assumption.

More precisely, for the 1,320 planes avoiding $z$, the joint intersection-size table is determined by that same integer $q$:

| Intersection with $P_1$ outside $z$ | 0 with $P_2$ | 1 with $P_2$ | 3 with $P_2$ |
| ---: | ---: | ---: | ---: |
| 0 | $4q-72$ | $312-6q$ | $2q$ |
| 1 | $312-6q$ | $288+9q$ | $240-3q$ |
| 3 | $2q$ | $240-3q$ | $q$ |

For either fixed plane, 240 away planes meet it in a line, as it has 20 lines avoiding $z$ and each lies in twelve other planes. Each of its twelve points other than $z$ belongs to 130 away planes, fixing the remaining marginal counts at 840 singletons and 240 empty intersections. Every point of $P_2$ outside $z$ belongs to twenty away planes meeting $P_1$ in a line, one for each of the twenty lines just counted. Summing across those twelve points gives the last row. The total product of the two off-center intersection sizes over the away planes is $12^2\cdot13-36\cdot4=1728$ by pair counting. This gives the central entry, and the margins force the rest. Nonnegativity yields **$18\le q\le52$**.

Run [the exact scalar check](verify.mjs) with `node verify.mjs` to reproduce the parameters, matrix coefficients and rational triangle bound.
