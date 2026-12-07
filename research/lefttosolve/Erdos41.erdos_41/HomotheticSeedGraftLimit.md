# Exact limiting graft price for dilates of any fixed seed

Fix $h\ge2$ and a finite nonnegative integer $B_h$ seed $F$ with at least two sites and maximum $T$. For each positive integer $t$, let $\lambda(tF)$ be the infimum of the universal rounded donor slopes $\lambda\ge1$ over all integer translations $C>htT+h$. The recipient contains $tF$ and every donor site $C+\lfloor\lambda b\rfloor$. The threshold has a finite two-phase circle-packing description, including in order three.

For $1\le k\le h$ and every distinct integer $a\in(h-k)F$, create a label $(a,k)$ with an arc of length $k$. Let $L(F)$ be the least circle circumference admitting phases $u,v$ such that the arcs with right endpoints
$$a u + k v \pmod {L(F)}$$
have disjoint interiors. Then $L(F)$ is a computable rational, and
$$\limsup_{t\to\infty}\lambda(tF)=L(F),\qquad
\lim_{n\to\infty}\lambda(n!F)=L(F).$$
The construction for the upper limit can take $C=htT+O_{F,h,\epsilon}(1)$ at any target circumference $L(F)+\epsilon$.

## From rounded images to a compact packing

For $t\ge h$, distinct old sums in a fixed donor-count family are separated by at least $t$, and the translation guard separates different donor counts in the unscaled tag list. At a rational slope $p/q$ in lowest terms the exact residue blocks of [RoundedGraftResiduePacking.md](RoundedGraftResiduePacking.md) yield circle arcs of lengths $k-(k-1)/q$ ending at $a(t\bmod\lambda)+k(C\bmod\lambda)$. At irrational slopes these arcs have their full lengths $k$. This follows by assigning each integer residue in the discrete packing a half-open interval of length $1/q$ ending there.

Along $t=n!$ each bounded universally safe rational slope must have denominator tending to infinity. Otherwise the numerator belongs to a finite set, and for all sufficiently large $n$ divides a nonzero difference of two old sites. The donor $\{0,z\}$ realizes this difference after scaling whenever its numerator divides it. Bounded real slopes together with the two circle phases have convergent subsequences after normalizing the circumference to one. Nonoverlap of interiors is closed in this limit for positive lengths, so every limit of safe slopes is at least $L(F)$.

Conversely an optimal packing scaled by a factor $>1$ gains strictly positive slack at every consecutive pair of arcs, keeping each required arc length fixed. Choose the enlarged circumference $L'$ irrational and arbitrarily close to $L(F)$. The feasible packing persists on an open neighbourhood of these circumference and phase values. For large $t$, choose a slope $\lambda$ arbitrarily near $L'$ with $t\bmod\lambda$ near the prescribed $u$. For example $\lambda=(t-u)/n$ with the integer $n$ nearest to $(t-u)/L'$ is within $O_{F,h,L'}(1/t)$ of $L'$; an arbitrarily small perturbation can make it irrational while preserving the required phase neighbourhood. Represent the target $u$ in the open circle neighbourhood to avoid a choice of seam. The rotation by 1 on the circle of circumference $L'$ has a finite initial orbit segment which is a fine net, since $L'$ is irrational. This net property persists for nearby circumferences. Therefore the integer $C$ can be selected from $[htT+h+1,htT+K]$ for a fixed $K$ depending on the phase neighbourhood, so that $C\bmod\lambda$ is near the target $v$. The true continuous packing criterion then certifies every donor at this slope. This proves both limit statements, including all large integer dilations for the upper bound.

A feasible circle is obtained by taking $u>h$, placing count groups far apart with $v>(hT+1)u+h$, and then choosing a large circumference. For rationality, set $x=u/L,\ y=v/L,\ d=1/L$ on the unit square. For every ordered difference of distinct labels $(a,k),(b,l)$ require
$$\{(a-b)x+(k-l)y\}\ge k d.$$
This bounds the clockwise gap into each source label; the reverse direction gives the corresponding bound at the other label. Since the coefficients are fixed integers there are finitely many regions of the unit square cut by lines $(a-b)x+(k-l)y\in\mathbb Z$. On any positive feasible region the floors are fixed and all remaining constraints in $(x,y,d)$ are linear with rational coefficients. Taking the maximum of $d>0$ over these finitely many bounded closed polyhedra yields a rational vertex. Points on a floor discontinuity for distinct labels cannot be positive feasible points, because the endpoints would coincide. Thus the polyhedral maximizer computes the original packing.

## Two sites in orders two through six

For $F=\{0,1\}$ the labels are precisely $(a,k)$ with $0\le a\le h-k$, $1\le k\le h$. The exact rational optima are:

| Order $h$ | Number of labels | $L(\{0,1\})$ | Feasible normalized phases $(x,y)$ |
|---:|---:|---:|---:|
| 2 | 3 | 4 | $(3/4,2/4)$ |
| 3 | 6 | 13 | $(7/13,3/13)$ |
| 4 | 10 | 30 | $(16/30,5/30)$ |
| 5 | 15 | 59 | $(40/59,5/59)$ |
| 6 | 21 | 102 | $(35/102,75/102)$ |

For instance, in order three any prescribed two-site seed $\{0,t\}$ as $t\to\infty$ admits every infinite $B_3$ donor with a common slope at most $13+o(1)$ and some integer translation exceeding $3t+3$. Along factorial $t$ this is best possible. The order-three lower certificate enumerates 82,160 triples of bounding planes and checks all relevant modular inequalities at vertices with positive candidate $d$. Each repeated directed label difference uses only its largest required $k$, an equivalent simplification. The code uses signed integer determinants. For $h\le6$ the absolute coefficients of $x,y,d$ are at most 6 and the left-hand constants have magnitude at most 11; all determinants are below $6\cdot 11^3$ and their products used for comparisons are far below $2^{53}$. [Exact vertex enumeration](two_site_circle_packing.js) · [Counts and certificates](receipts/two-site-circle-packing.json)

In order three there is also an elementary proof of the lower bound and the attaining four-site difference set. [Difference-set characterization](CircleGraftDifferenceSets.md)
