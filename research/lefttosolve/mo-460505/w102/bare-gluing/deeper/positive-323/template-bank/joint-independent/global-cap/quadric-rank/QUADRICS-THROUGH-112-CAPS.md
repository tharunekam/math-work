# Quadrics through a projective ternary 112-cap

Let $S$ be any cap of 112 points in $PG(6,3)$. The space of homogeneous quadratic forms on the seven vector coordinates that vanish on $S$ has dimension at most one. Its only possible nonzero member up to scalar is a parabolic form of rank seven or an elliptic form of rank six. Equivalently, the matrix obtained by evaluating the 28 quadratic monomials on the 112 projective representatives has rank at least 27 over the ternary field. Squaring a nonzero ternary scalar gives one, so both the evaluation matrix and its kernel are independent of the signs of the representatives.

Every completion in the W102 translation branch would supply such a cap through its 112 short projective directions. The argument here applies to every projective ternary 112-cap. It requires neither the existence of a translation design nor an enumeration of specimen 323.

## Possible single quadrics

For a rank $r$ quadratic form in seven variables let $R$ be its radical, of vector dimension $7-r$, and let the base be the nonsingular quadric in the quotient by $R$. In odd characteristic a form on the radical vanishes identically. The inverse image of a totally singular projective flat of the base is a projective flat of dimension $7-r$ plus its projective dimension. The inverse images cover the zero locus. Counting a family of such flats in which each base point occurs equally often gives the following bounds. Vertex points, if present, occur in every inverse image, which only strengthens the upper bounds.

| Rank and base | Upper bound on cap in zero locus | Reason |
|---|---:|---|
| 1 | 56 | The zero locus is a projective hyperplane. |
| 2, anisotropic | 20 | Only the projective radical $PG(4,3)$ is present. |
| 2, split | 110 | The two hyperplanes meet in $PG(4,3)$. The intersection has at most 20 cap points. The two disjoint affine $AG(5,3)$ pieces have at most 45 each. |
| 3 | 80 | Four singular projective base points lift to four copies of $PG(4,3)$, each meeting the cap at most 20 times. |
| 4, elliptic | 100 | Ten singular projective base points lift to ten copies of $PG(3,3)$, each meeting the cap at most 10 times. |
| 4, hyperbolic | 80 | Sixteen base points, covered uniformly by lines of size four. The lifted lines are $PG(4,3)$, so the bound is $16\cdot 20/4$. |
| 5 | 100 | Forty base points, covered uniformly by lines of size four. The lifted lines are $PG(3,3)$, so the bound is $40\cdot 10/4$. |
| 6, hyperbolic | 100 | The 130 base points are covered uniformly by generator planes of size 13. Each lifted plane is $PG(3,3)$, so the bound is $130\cdot 10/13$. |
| 6, elliptic | 112 | The 112 base points are covered uniformly by lines. The lifted lines are planes, each meeting the cap in at most four. |
| 7 | 112 | The 364 points of the parabolic quadric are covered uniformly by its 13-point generator planes. Each plane contains at most four cap points. |

Here a projective plane over the ternary field has cap bound four. A five-cap would have no tangent line because every point would pair with the other four on its four lines. An exterior point would then partition the odd number five into line intersections of even size. In a projective 3-space, the four planes through a cap secant each contain at most two further cap points, giving the bound ten. For the projective cap maxima 20 and 56 in dimensions four and five and the affine maximum 45 in dimension five see the survey by Bierbrauer and Edel, *Large caps in projective Galois spaces*, section 3. [Survey](https://www.mathi.uni-heidelberg.de/~yves/Papers/CapSurvey.pdf)

Over the ternary field, diagonalization leaves diagonal entries 1 or −1 on the nonsingular quotient. The independent basis vectors (1,1) and (1,−1) interchange diagonal blocks (1,1) and (−1,−1). Thus at most one minus sign is needed. In odd dimension multiplying the form by −1 identifies the two zero loci, so the listed diagonal representatives exhaust all cases.

The finite incidence counts in the table can also be computed by enumerating the standard diagonal forms. The local replay checks every singular point and every totally singular line of the required nonsingular bases and counts their generator-plane incidences. Run `node enumerate-polar-sections.mjs` in this directory. The exact source is frozen at 09176b95cd3932c1b535209dfefa95d88c5ae394.

## Counting secants on the two remaining types

A secant here is a projective line joining two points of $S$. It is counted on a quadric when the entire projective line is on the quadric. There are $\binom{112}{2}=6216$ secants.

In rank seven the parabolic quadric has 1,120 generator planes, 40 through each singular point and four through each totally singular line. The total of the cap sizes of these plane sections is $112\cdot 40=1120\cdot 4$. Every section therefore has four cap points, hence six secants. The number of secants entirely on the quadric is $1120\cdot 6/4=1680$.

In rank six elliptic the projective vertex is a single point $v$. The base elliptic quadric in $PG(5,3)$ has 112 points, 280 lines, and ten lines through each point. Their inverse images are 280 projective planes. Each nonvertex point of the cone is on ten of these planes, whereas the vertex is on all 280. The section total is at most $280\cdot 4=1120=10\cdot 112$, so $v$ does not belong to $S$ and every lifted plane has four cap points. Let $m$ count the lines through $v$ supporting two cap points. Every other secant entirely on the cone occurs on exactly one lifted plane, since its projection is a base line. A secant through $v$ occurs on ten lifted planes. Thus the cone contains $1680-9m$ secants.

## A pencil cannot contain the cap

Suppose two independent forms vanish on $S$. The pencil they span has four projective members. Let $e$ be the number of rank-six elliptic members, and $B$ their common zero set. A point of $B$ is counted four times among the zero loci of the pencil. Every other projective point of $PG(6,3)$ is counted once. The two possible zero-locus sizes are 364 for rank seven and $1+3\cdot 112=337$ for rank six elliptic. Thus

$$
 |B|=\frac{4\cdot 364-27e-1093}{3}=121-9e.
$$

As $S ⊆  B$, only $e=0,1$ are possible.

On each secant the restrictions of the two forms vanish at the same two distinct cap points. Binary homogeneous quadratics vanishing at two distinct projective points form a one-dimensional space, as is seen by choosing those points as the two coordinate axes. Consequently one pencil member contains the entire secant, unless all four do. If $L$ denotes the number of cap secants entirely in $B$, the sum of the four secant counts is $6216+3L$.

If $e=0$, this sum is 6720, giving $L=168$. Each of these lines has two other points, both in $B ∖  S$. A pair of points determines its projective line, and there are only $\binom{9}{2}=36$ such pairs. This is impossible.

If $e=1$, then $B=S$, so $L=0$. The four secant counts give $6720-9m=6216$, hence $m=56$. These lines through the vertex are disjoint away from the vertex and each contains precisely two cap points. They partition $S$ into 56 double fibres.

Choose a nonsingular pencil member $F$. Its value $F(v)$ is nonzero because $v$ is on the elliptic cone but lies outside $B=S$. The polar hyperplane $H$ of $v$ for $F$ misses every point on a double fibre that belongs to $S$. Indeed, on the three affine lifts $x+tv$ in each such fibre, $F(x+tv)$ is a quadratic polynomial in $t$ with leading coefficient $F(v)\ne 0$. At either of its two distinct roots the derivative is nonzero. The derivative is the polar form evaluated on $(x+tv,v)$, so neither cap point lies in $H$.

On the other hand the two homogeneous quadratics of the pencil have a common nonzero vector in the six-dimensional vector space underlying $H$. For a direct proof, sum $(1-Q_1(x)^2)(1-Q_2(x)^2)$ over that vector space modulo three. This sum counts common zeros modulo three. Each monomial in the product has degree at most eight. In six variables at least one of its exponents is zero or one. Summing that variable over the ternary field gives zero in both cases. The number of common zeros is therefore divisible by three and includes the zero vector, so at least one nonzero vector is present. Its projective point is in $H ∩ B$, giving the contradiction.

## Consequence in a vector-host model

If a homogeneous quadratic $Q$ vanishes on the model's short cap, put the four short directions of each native projective plane at the four projective points $(\pm1,\pm1,\pm1)$. Evaluation at these four points forces the mixed terms to vanish and the three diagonal coefficients to sum to zero. The three diagonal directions $e_i$ are the three hole directions of the host, while the six remaining nonshort leaves are $e_i ± e_j$. Opposite the hole $e_k$, the two leaves take the value  $-Q(e_k)$. If $N_t$ counts all projective points with $Q=t$ and $D_t$ counts the global projective holes with $Q=t$, then

$$
 N_t - 112\,\mathbf{1}_{t=0} = D_t + 2 D_{-t}.
$$

The local signed-cycle hypothesis here is additional to the cap theorem. The rank bound itself uses only the projective cap.
