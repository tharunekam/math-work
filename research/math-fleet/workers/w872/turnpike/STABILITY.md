# Stable reconstruction from the differences of a B₃ set

Let $A$ be a nonempty finite set of integers with unique three-term multiset sums. Write $D=A-A$. For a finite set $B$ of $m>2$ integers, let $e$ count the unordered pairs in $B$ whose difference lies outside $D$. Define $k$ to be the largest intersection of $B$ with a translate of $A$ or of $-A$. Then

$$
 e\ge (m-k)(k-2).
$$

If $e\le(m-2)^2/8$, the more informative branch of this quadratic holds:

$$
 m-k\ \le\ \frac{m-2-\sqrt{(m-2)^2-4e}}{2}.
$$

In particular, when $e=o(m^2)$ and $m\to\infty$, one translate contains all but at most $(1+o(1))e/m$ elements. No additive uniqueness assumption on $B$ is needed. The constant and quadratic are attained even when $B$ is itself a B₃ set.

The predecessor proved exact reconstruction and the error bound $6e/m$ for $m\ge10$ and $e\le m^2/100$. The argument here gives the square-root formula, asymptotic coefficient one, equality examples, and a sharp power-spectrum gap. [Earlier reconstruction proof](https://github.com/tharunekam/math-work/blob/08d979737443e414635bb24b2f581af083f26be0/research/math-fleet/workers/w34/runs/20261204-erdos241/RESEARCH_IRREDUCIBLE_MASK_FACTOR.md)

## Geometry of good pairs

Call $u,v$ adjacent when they are distinct and $u-v\in D$. Every translate of either sign is a clique. If $x\notin t+A$, each neighbor $y=t+a$ in that translate gives
$$
x-t=a+b-c,\qquad a,b,c\in A.
$$
Here $c\notin\{a,b\}$, since otherwise $x-t\in A$. Two such representations give equal three-term sums after moving each negative term to the other side. Uniqueness forces the negative terms to agree and the unordered positive pairs to agree. At most two choices for $a$ remain. Reflection gives the same outside-neighbor bound for $t-A$. Counting missing pairs between a maximal intersection and its complement proves $e\ge(m-k)(k-2)$.

Every adjacent pair $u,v$ lies in two explicit cliques. Write $u=t+a, v=t+b$ for $a,b\in A$, $a\ne b$. Both $L=t+A$ and $L'=t+a+b-A$ contain the pair. A common neighbor outside $L$ has $u,v$ as its two neighbors in $L$, so the unordered positive pair in the preceding argument is precisely $\{a,b\}$. It follows that this common neighbor belongs to $L'$.

Let $d_v$ be the number of missing neighbors of $v\in B$. Assuming there is a good edge, the average of $d_u+d_v$ over good edges is at most $4e/m$. Indeed its numerator is $\sum_v d_v(m-1-d_v)$, and $\sum d_v=2e, \sum d_v^2\ge4e^2/m$. Dividing by $m(m-1)/2-e$ gives the claim. For one such edge, at least $m-2-4e/m$ other vertices are common neighbors. The two covering translates each contain both endpoints, which yields
$$
k\ge (m+2)/2-2e/m.
$$
Under $e\le(m-2)^2/8$ a good edge exists, and $4e/m <\sqrt{(m-2)^2-4e}$. The displayed bound places $k$ strictly above the smaller root of $(m-k)(k-2)=e$, proving the assertion.

## Both sets can have unique triple sums at equality

Take $A=\{4^j:0\le j<m\}$. Keep two distinct anchors $a,b\in A$, and partition the other powers into $S,T$ with $|S|\ge|T|$. Set
$$
 B=\{a,b\}\cup S\cup\{a+b-t:t\in T\}.
$$
All the displayed labels are distinct. To check the stronger B₃ property directly, expand an unordered triple of the displayed labels in the basis of powers of four. At the two anchors and the elements of $S$ the coefficients lie in $[0,3]$, and at the elements of $T$ they lie in $[-3,0]$. If two expanded sums agree, subtract them. Each coefficient of the difference lies between $-3$ and $3$. Reduction modulo four and successive division by four force every coefficient to vanish. The $T$-coordinates recover all reflected-label multiplicities, the $S$-coordinates recover the unchanged ones, and subtracting the reflected contributions recovers both anchor multiplicities.

For $t\in T$, the point $a+b-t$ is outside $A$ and has exactly $a,b$ as neighbors in $A$. The reflected points and anchors all belong to $a+b-A$. The only missing pairs are between $S$ and the reflected points. Every translate is a clique, so none can contain members of both exclusive wings. Hence $k=2+|S|$, $m-k=|T|$ and $e=|S||T|=(k-2)(m-k)$. At small enough $|T|$ the square-root bound holds at equality. Translation makes the example positive if desired.

## Fourier consequence and its connection to the root

For two B₃ sets $A,B$ of equal cardinality $m$, put $F_U(\theta)=\sum_{u\in U}e^{2\pi i u\theta}$. The coefficient at zero of $|F_U|^2$ is $m$, and every other coefficient is the indicator of a nonzero difference because a B₃ set is Sidon. Both sets have the same number of positive differences. Parseval gives the exact formula
$$
 \int_0^1 (|F_A(\theta)|^2-|F_B(\theta)|^2)^2\,d\theta=4e.
$$
Thus sufficiently close unnormalized power spectra force a quantitative overlap, up to translation and reflection. For every $m\ge4$, incongruent $m$-point B₃ sets have spectral discrepancy at least $4(m-3)$. Indeed, removing the smaller endpoint of every missing pair discards at most $e$ points and leaves a clique. Exact reconstruction puts this clique in a single signed translate, so $e\ge m-k$. For $k\le2$ this already gives $e\ge m-2$. For $3\le k\le m-1$, the cut bound yields $e\ge(m-k)(k-2)\ge m-3$, since the difference is $(m-k-1)(k-3)$. The construction with $|T|=1$ attains $4(m-3)$ for every $m\ge4$. Both the missing-pair and spectral conclusions here are unconditional in the error size.

## Characterization at the first nonzero discrepancy

For two incongruent $m$-point B₃ sets with $m\ge4$, the discrepancy equals $4(m-3)$ if and only if, after a translation or reflection, one set is obtained from the other by replacing one point $c$ by $a+b-c$ for distinct retained points $a,b$. This equivalence assumes that both sets are B₃.

Suppose $e=m-3$. The deletion argument gives $k\ge3$, and the cut inequality gives $k=3$ or $k=m-1$. In the exceptional case $k=3<m-1$, no two missing edges can meet. If they did, their common vertex together with one endpoint of each other missing edge would cover all missing edges with at most $e-1$ points. The remaining four or more points form a clique and thus fit in one signed translate. Consequently the $m-3$ missing edges form a matching and $2(m-3)\le m$. This leaves $m=5,6$.

For $m=5$ choose a vertex $v$ outside the two missing edges. For $m=6$ choose an endpoint of any missing edge. In either case four neighbors of $v$ induce a four-cycle: the only missing edges among them are two disjoint pairs. Write $z-v=r_z-s_z$ in its unique nonzero $A$-difference representation for each of the four neighbors. Two of these vertices are adjacent exactly when their ordered pairs share their first coordinate or their second coordinate, by the three-term multiset identity. For two opposite vertices in the cycle, both coordinates differ. Their other two common neighbors must occupy the two remaining corners of the corresponding rectangle. Adding the differences at opposite corners gives the same sum in the two ways. Adding $2v$ gives an equality of two different unordered pair sums in $B$, contrary to the Sidon property. Thus $k=m-1$ throughout.

Orient and translate $A$ so that the common set $C$ has size $m-1$. Write $A=C\cup\{c\}$ and $B=C\cup\{x\}$. The outside point $x$ has exactly two neighbors $a,b$ in $C$. The outside-neighbor proof gives $x=a+b-d$ for $d\in A$. If $d\in C$, the equality $x+d=a+b$ violates the Sidon property in $B$. Therefore $d=c$. Conversely, for a replacement of this form the outside point sees $a,b$ and at most those two points in $A$. All differences inside $C$ are allowed, giving $e=m-3$.

## Endpoint reflections in an interval record

Let $A$ have minimum diameter among integer B₃ sets of its cardinality $m\ge4$. Write $\ell=\min A$, $r=\max A$, $u=\min(A\setminus\{\ell\})$, and $s=\max(A\setminus\{r\})$. For two distinct interior points $a,b$, replace $r$ by $w=a+b-r$. By the Sidon property, $w\notin A$. Since $w<s$, the new diameter is $s-\min(\ell,w)$, strictly smaller than $r-\ell$ if and only if $a+b>\ell+s$. At the other endpoint, the analogous replacement reduces the diameter if and only if $a+b<r+u$. As $\ell+s<r+u$, every unordered pair of distinct interior anchors permits at least one diameter-reducing replacement.

For each such choice let $c$ denote the displaced endpoint. The resulting set must fail to be B₃ by minimum diameter. Cancel common terms in a collision, orient it to put the new point on the left, and let $p$ be its remaining multiplicity. Then for some $1\le p\le j\le3$ one has
$$
p(a+b)+\sum X = pc+\sum Y,
\qquad |X|=j-p,\quad |Y|=j,
$$
where $X,Y$ are disjoint multisets supported in $A\setminus\{c\}$. The two sides remain formally different because the endpoint occurs on the right and never on the left. Their numbers of terms are equal to $j+p$, and at least four terms must remain on each side after any further cancellation, by B₃. Consequently at least one endpoint has such witnesses for at least $\lceil\binom{m-2}{2}/2\rceil$ different anchor pairs. At a fixed endpoint the reflected values are distinct since $A$ is Sidon. These are restrictions on a minimizing set. They supply no estimate yet for how many of the required four-, five-, and six-term relations can coexist.

The same obstruction works with $a=b$. In that case Sidon uniqueness still excludes $2a-c$ from $A$. Different anchor multisets yield different sites for a fixed endpoint. A coincident site from opposite endpoints would give $a+b+\ell=a'+b'+r$, an equality of distinct three-term multisets because every anchor is interior. There are therefore at least $\binom{m-1}{2}$ distinct banned replacement sites using all size-two multisets of the $m-2$ interior points.

Let $h$ be the term count per side after canceling the substituted identity fully. At most $j+p-h\le p+3-h$ summands have canceled on each side. For distinct anchors, at least $h-3$ copies of each anchor survive opposite the endpoint. For a repeated anchor at least $p+h-3$ copies survive there. At order four, a reduced identity can account for at most six anchor multisets. With only one possible endpoint side, the opposite side has at most four positions. If the two endpoints lie on opposite sides, each side has at most three interior positions, giving at most $3+3$ choices. At orders five and six the multiplicity requirement allows at most one anchor multiset on each side. Thus an interval minimizer has at least $\lceil\binom{m-1}{2}/6\rceil$ distinct reduced endpoint identities of orders four through six. This is a necessary condition also when some of the witnesses have repeated labels.

The estimate constrains arguments that compare an interval extremizer with a reference B₃ construction by matching difference frequencies. A proof of Erdős 241 still needs a bound on the size of an arbitrary interval extremizer. This theorem by itself supplies no reference construction at small spectral distance from such an extremizer.

## Reproducible finite checks

`python3 -I verify_stability.py` checks 18,072 pairs of finite sets and verifies 64 equality cases with both sets B₃. `python3 -I verify_turnpike.py` checks exact containment for 35,633 competitors arising from 2,107 B₃ sets. `python3 -I verify_turnpike_equality.py` checks the equality characterization in both directions on 900,507 incongruent pairs, including 3,726 equality cases. All three commands exited zero. The numerical checks supplement the proof above.
